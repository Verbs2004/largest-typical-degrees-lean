/-
Finite L-ensembles and their resolvent correlation kernels.

If the principal minors of `L` are nonnegative and `det (1 + L)` is positive,
normalizing the principal-minor weights gives an actual finite configuration
law.  The accepted determinant expansion identifies its generating function,
and a direct matrix calculation identifies the correlation kernel as
`L * (1 + L)⁻¹`.
-/
import DeterminantalExpansion

open scoped BigOperators Matrix ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unnormalized configuration weight of an `L`-ensemble. -/
noncomputable def lEnsembleWeight (L : Matrix ι ι ℝ) (S : Finset ι) : ℝ :=
  principalMinor L S

/-- The total unnormalized weight is `det (1 + L)`. -/
theorem sum_lEnsembleWeight (L : Matrix ι ι ℝ) :
    ∑ S : Finset ι, lEnsembleWeight L S = (1 + L).det := by
  have h := sum_subsetWeight_det_submatrix L (fun _ => 1) (fun _ => 1)
  simpa [lEnsembleWeight, subsetWeight, principalMinor, mul_comm] using h

/-- Normalized real configuration weight of a finite `L`-ensemble. -/
noncomputable def lEnsembleRealWeight (L : Matrix ι ι ℝ) (S : Finset ι) : ℝ :=
  lEnsembleWeight L S / (1 + L).det

lemma lEnsembleRealWeight_nonneg (L : Matrix ι ι ℝ)
    (hminor : ∀ S : Finset ι, 0 ≤ principalMinor L S)
    (hZ : 0 < (1 + L).det) (S : Finset ι) :
    0 ≤ lEnsembleRealWeight L S :=
  div_nonneg (hminor S) hZ.le

lemma sum_lEnsembleRealWeight (L : Matrix ι ι ℝ)
    (hminor : ∀ S : Finset ι, 0 ≤ principalMinor L S)
    (hZ : 0 < (1 + L).det) :
    ∑ S : Finset ι, lEnsembleRealWeight L S = 1 := by
  simp only [lEnsembleRealWeight]
  rw [← Finset.sum_div, sum_lEnsembleWeight]
  exact div_self hZ.ne'

/-- The actual probability law with principal-minor configuration weights. -/
noncomputable def lEnsemblePMF (L : Matrix ι ι ℝ)
    (hminor : ∀ S : Finset ι, 0 ≤ principalMinor L S)
    (hZ : 0 < (1 + L).det) : PMF (Finset ι) :=
  PMF.ofFintype (fun S => ENNReal.ofReal (lEnsembleRealWeight L S)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun S _ => lEnsembleRealWeight_nonneg L hminor hZ S),
      sum_lEnsembleRealWeight L hminor hZ]
    norm_num)

@[simp] theorem lEnsemblePMF_apply (L : Matrix ι ι ℝ)
    (hminor : ∀ S : Finset ι, 0 ≤ principalMinor L S)
    (hZ : 0 < (1 + L).det) (S : Finset ι) :
    lEnsemblePMF L hminor hZ S = ENNReal.ofReal (lEnsembleRealWeight L S) := rfl

/-- The generating function before resolvent simplification. -/
theorem configurationGenerating_lEnsemble (L : Matrix ι ι ℝ)
    (hminor : ∀ S : Finset ι, 0 ≤ principalMinor L S)
    (hZ : 0 < (1 + L).det) (z : ι → ℝ) :
    configurationGenerating (lEnsemblePMF L hminor hZ) z =
      (1 + Matrix.diagonal z * L).det / (1 + L).det := by
  classical
  unfold configurationGenerating
  simp_rw [configurationWeight, lEnsemblePMF_apply,
    ENNReal.toReal_ofReal (lEnsembleRealWeight_nonneg L hminor hZ _)]
  simp only [lEnsembleRealWeight]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  have h := sum_subsetWeight_det_submatrix L z (fun _ => 1)
  simpa [lEnsembleWeight, subsetWeight, principalMinor, mul_comm] using h

/-- The resolvent identity in the exact form used for generating determinants. -/
theorem realProjectionTilt_lEnsemble_resolvent (L : Matrix ι ι ℝ)
    (hZ : (1 + L).det ≠ 0) (z : ι → ℝ) :
    realProjectionTilt (L * (1 + L)⁻¹) z =
      (1 + Matrix.diagonal z * L) * (1 + L)⁻¹ := by
  let A : Matrix ι ι ℝ := 1 + L
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr hZ
  have hinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hdiag : Matrix.diagonal (fun i => z i - 1) = Matrix.diagonal z - 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  change 1 + Matrix.diagonal (fun i => z i - 1) * (L * A⁻¹) =
    (1 + Matrix.diagonal z * L) * A⁻¹
  calc
    1 + Matrix.diagonal (fun i => z i - 1) * (L * A⁻¹) =
        A * A⁻¹ + Matrix.diagonal (fun i => z i - 1) * (L * A⁻¹) := by
      rw [hinv]
    _ = (A + Matrix.diagonal (fun i => z i - 1) * L) * A⁻¹ := by
      simp only [← Matrix.mul_assoc, ← Matrix.add_mul]
    _ = (1 + Matrix.diagonal z * L) * A⁻¹ := by
      congr 1
      rw [hdiag, Matrix.sub_mul]
      dsimp [A]
      noncomm_ring

/-- **Generating determinant of a finite `L`-ensemble.** -/
theorem hasProjectionGenerating_lEnsemble (L : Matrix ι ι ℝ)
    (hminor : ∀ S : Finset ι, 0 ≤ principalMinor L S)
    (hZ : 0 < (1 + L).det) :
    HasProjectionGenerating (lEnsemblePMF L hminor hZ) (L * (1 + L)⁻¹) := by
  intro z
  rw [configurationGenerating_lEnsemble L hminor hZ z,
    realProjectionTilt_lEnsemble_resolvent L hZ.ne' z, Matrix.det_mul,
    Matrix.det_nonsing_inv]
  simp [div_eq_mul_inv]

/-- Every required-site correlation of a finite `L`-ensemble is the principal
minor of its resolvent kernel. -/
theorem pmfMeasureReal_required_lEnsemble (L : Matrix ι ι ℝ)
    (hminor : ∀ S : Finset ι, 0 ≤ principalMinor L S)
    (hZ : 0 < (1 + L).det)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    (A : Finset ι) :
    (lEnsemblePMF L hminor hZ).toMeasure.real {s | A ⊆ s} =
      principalMinor (L * (1 + L)⁻¹) A :=
  pmfMeasureReal_required_eq_principalMinor
    (hasProjectionGenerating_lEnsemble L hminor hZ) A

/-- Mixed required/avoided correlations of a finite `L`-ensemble. -/
theorem pmfMeasureReal_mixed_lEnsemble (L : Matrix ι ι ℝ)
    (hminor : ∀ S : Finset ι, 0 ≤ principalMinor L S)
    (hZ : 0 < (1 + L).det)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    {A B : Finset ι} (hAB : Disjoint A B) :
    (lEnsemblePMF L hminor hZ).toMeasure.real {s | A ⊆ s ∧ Disjoint s B} =
      (projectionCorrelationMatrix (L * (1 + L)⁻¹) A B).det :=
  pmfMeasureReal_mixed_eq_det (hasProjectionGenerating_lEnsemble L hminor hZ) hAB

end LargestTypicalDegrees.Concentration
