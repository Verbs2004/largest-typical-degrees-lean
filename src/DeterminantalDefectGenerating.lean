/-
Generating determinants under complementation and diagonal involutions.

The complementation theorem is proved for every real choice of generating
variables, including zeros.  It uses the finite required-site expansion and
the accepted mixed-correlation complementation principle.
-/
import DeterminantalComplement
import DeterminantalExpansion

open scoped BigOperators Matrix ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expand a finite configuration generating function in required-site
correlations.  This is the finite identity obtained from `z = (z - 1) + 1`. -/
theorem configurationGenerating_eq_sum_required (p : PMF (Finset ι)) (z : ι → ℝ) :
    configurationGenerating p z =
      ∑ A : Finset ι, mixedConfigurationWeight p A ∅ * ∏ i ∈ A, (z i - 1) := by
  classical
  have hprod (s : Finset ι) :
      (∏ i ∈ s, z i) = ∑ A ∈ s.powerset, ∏ i ∈ A, (z i - 1) := by
    simpa using Finset.prod_add (fun i => z i - 1) (fun _ => 1) s
  have hsum (s : Finset ι) (f : Finset ι → ℝ) :
      (∑ A : Finset ι, if A ⊆ s then f A else 0) = ∑ A ∈ s.powerset, f A := by
    calc
      _ = ∑ A ∈ Finset.univ.filter (fun A : Finset ι => A ⊆ s), f A := by
        rw [Finset.sum_filter]
      _ = _ := by
        congr 1
        ext A
        simp [Finset.mem_powerset]
  unfold configurationGenerating
  simp_rw [hprod, Finset.mul_sum]
  unfold mixedConfigurationWeight
  simp only [Finset.disjoint_empty_right, and_true]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [hsum]

/-- **Generating-determinant form of complementation.**  Flipping membership
at `Z` replaces the kernel by the row-complemented kernel. -/
theorem hasProjectionGenerating_flipConfiguration
    (p : PMF (Finset ι)) (K : Matrix ι ι ℝ)
    (hgen : HasProjectionGenerating p K) (Z : Finset ι) :
    HasProjectionGenerating (p.map (flipConfiguration Z)) (complementKernel K Z) := by
  classical
  intro z
  rw [configurationGenerating_eq_sum_required]
  have hreq (A : Finset ι) :
      mixedConfigurationWeight (p.map (flipConfiguration Z)) A ∅ =
        principalMinor (complementKernel K Z) A := by
    rw [← pmfMeasureReal_mixedConfigurationEvent]
    simpa using pmfMeasureReal_required_flipConfiguration p K hgen Z A
  simp_rw [hreq]
  have hdet := sum_subsetWeight_det_submatrix (complementKernel K Z)
    (fun i => z i - 1) (fun _ => 1)
  simpa [subsetWeight, principalMinor, realProjectionTilt, mul_comm] using hdet

/-- Conjugation of a kernel by a function on its indices. -/
noncomputable def pointwiseGauge (K : Matrix ι ι ℝ) (e : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => e i * K i j * e j

/-- A diagonal involution does not change a projection generating determinant. -/
theorem det_realProjectionTilt_pointwiseGauge (K : Matrix ι ι ℝ) (e : ι → ℝ)
    (he : ∀ i, e i * e i = 1) (z : ι → ℝ) :
    (realProjectionTilt (pointwiseGauge K e) z).det = (realProjectionTilt K z).det := by
  let D : Matrix ι ι ℝ := Matrix.diagonal e
  have hDD : D * D = 1 := by
    dsimp [D]
    rw [Matrix.diagonal_mul_diagonal]
    simp [he]
  have hcomm (w : ι → ℝ) : D * Matrix.diagonal w = Matrix.diagonal w * D := by
    dsimp [D]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have hgauge : pointwiseGauge K e = D * K * D := by
    ext i j
    simp only [pointwiseGauge, D, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have htilt : realProjectionTilt (pointwiseGauge K e) z =
      D * realProjectionTilt K z * D := by
    rw [hgauge]
    unfold realProjectionTilt
    let W : Matrix ι ι ℝ := Matrix.diagonal (fun i => z i - 1)
    change 1 + W * (D * K * D) = D * (1 + W * K) * D
    have hW : W * (D * K * D) = D * (W * K) * D := by
      calc
        W * (D * K * D) = (W * D) * (K * D) := by noncomm_ring
        _ = (D * W) * (K * D) := by rw [← hcomm]
        _ = D * (W * K) * D := by noncomm_ring
    calc
      1 + W * (D * K * D) = D * D + D * (W * K) * D := by rw [← hW, hDD]
      _ = D * (1 + W * K) * D := by noncomm_ring
  rw [htilt, Matrix.det_mul, Matrix.det_mul]
  have hdet : D.det * D.det = 1 := by
    rw [← Matrix.det_mul, hDD, Matrix.det_one]
  calc
    D.det * (realProjectionTilt K z).det * D.det =
        (D.det * D.det) * (realProjectionTilt K z).det := by ring
    _ = _ := by rw [hdet, one_mul]

/-- Generating-determinantal laws are invariant under diagonal involutions. -/
theorem hasProjectionGenerating_pointwiseGauge {p : PMF (Finset ι)}
    {K : Matrix ι ι ℝ} (hgen : HasProjectionGenerating p K) (e : ι → ℝ)
    (he : ∀ i, e i * e i = 1) :
    HasProjectionGenerating p (pointwiseGauge K e) := by
  intro z
  rw [det_realProjectionTilt_pointwiseGauge K e he z]
  exact hgen z

end LargestTypicalDegrees.Concentration


namespace LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Required-site principal minors determine the full generating determinant. -/
theorem hasProjectionGenerating_of_required_eq_principalMinor
    {p : PMF (Finset ι)} {K : Matrix ι ι ℝ}
    (h : ∀ A : Finset ι, mixedConfigurationWeight p A ∅ = principalMinor K A) :
    HasProjectionGenerating p K := by
  intro z
  rw [configurationGenerating_eq_sum_required]
  simp_rw [h]
  have hdet := sum_subsetWeight_det_submatrix K (fun i => z i - 1) (fun _ => 1)
  simpa [subsetWeight, principalMinor, realProjectionTilt, mul_comm] using hdet

/-- A finite configuration law has a given projection generating determinant
iff its required-site correlations are precisely the principal minors. -/
theorem hasProjectionGenerating_iff_required_eq_principalMinor
    {p : PMF (Finset ι)} {K : Matrix ι ι ℝ} :
    HasProjectionGenerating p K ↔
      ∀ A : Finset ι, mixedConfigurationWeight p A ∅ = principalMinor K A := by
  constructor
  · intro h A
    exact mixedConfigurationWeight_eq_principalMinor h A
  · exact hasProjectionGenerating_of_required_eq_principalMinor

end LargestTypicalDegrees.Concentration
