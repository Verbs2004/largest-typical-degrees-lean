/-
Spectral variance and crossing mass for finite Bessel windows.
-/
import BesselBernstein
import BesselInfiniteCrossing
import ContractionDeterminantalLaw
import VarianceBernstein
import ProjectionVariance

noncomputable section

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate Classical
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum of squared eigenvalues is the matrix's squared Frobenius norm.
The proof is unitary invariance of trace using the accepted spectral factor. -/
theorem sum_eigenvalues_sq_eq_sum_sq_entries (K : Matrix ι ι ℝ)
    (hK : K.PosSemidef) :
    (∑ k, hK.isHermitian.eigenvalues k ^ 2) = ∑ i, ∑ j, K i j ^ 2 := by
  let hH := hK.isHermitian
  let U : Matrix ι ι ℝ := positiveSpectralFactor K hK
  let D : Matrix ι ι ℝ := Matrix.diagonal (fun k => hH.eigenvalues k ^ 2)
  have hU : Uᵀ * U = 1 := positiveSpectralFactor_gram K hK
  have hrecon : positiveSpectralFactor K hK *
      Matrix.diagonal hH.eigenvalues * (positiveSpectralFactor K hK)ᵀ = K :=
    positiveSpectralFactor_reconstruction K hK
  have hdiag : Matrix.diagonal hH.eigenvalues * Matrix.diagonal hH.eigenvalues = D := by
    simpa [D, Matrix.diagonal_mul_diagonal, pow_two]
  have hsq : K * K = U * D * Uᵀ := by
    calc
      K * K = (U * Matrix.diagonal hH.eigenvalues * Uᵀ) *
          (U * Matrix.diagonal hH.eigenvalues * Uᵀ) := by rw [hrecon]
      _ = U * Matrix.diagonal hH.eigenvalues * (Uᵀ * U) *
          Matrix.diagonal hH.eigenvalues * Uᵀ := by noncomm_ring
      _ = U * (Matrix.diagonal hH.eigenvalues * Matrix.diagonal hH.eigenvalues) *
          Uᵀ := by rw [hU]; noncomm_ring
      _ = U * D * Uᵀ := by rw [hdiag]
  have hfrob : (K * K).trace = ∑ i, ∑ j, K i j ^ 2 := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _hi
    apply Finset.sum_congr rfl
    intro j _hj
    have H := congrFun (congrFun hH i) j
    simp only [Matrix.conjTranspose_apply, star_trivial] at H
    simpa only [pow_two, H]
  rw [← hfrob, hsq, Matrix.trace_mul_cycle, hU, one_mul]
  simp [D, Matrix.trace_diagonal]

/-- Spectral Bernoulli variance is exactly diagonal-minus-interior-second-
moment, without any idempotence assumption on the finite compression. -/
theorem spectral_bernoulliVariance_eq_projectionIntervalVariance
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef) :
    (∑ k, hK.isHermitian.eigenvalues k * (1 - hK.isHermitian.eigenvalues k)) =
      projectionIntervalVariance K Finset.univ := by
  unfold projectionIntervalVariance
  change _ = K.trace - ∑ i, ∑ j, K i j ^ 2
  rw [hK.isHermitian.trace_eq_sum_eigenvalues, ← sum_eigenvalues_sq_eq_sum_sq_entries K hK,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _hk
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- The variance of the spectral Bernoulli representation of an actual Bessel
window count. -/
noncomputable def besselWindowSpectralVariance (I : Finset ℤ) (t : ℝ) : ℝ :=
  ∑ k, (besselWindowKernel_posSemidef I (2 * t)).isHermitian.eigenvalues k *
    (1 - (besselWindowKernel_posSemidef I (2 * t)).isHermitian.eigenvalues k)

/-- Spectral variance is the sum of the exterior masses of the infinite Bessel
projection rows. -/
theorem besselWindowSpectralVariance_eq_rowCrossing (I : Finset ℤ) (t : ℝ) :
    besselWindowSpectralVariance I t =
      ∑ i : I, ∑' j : ℤ, if j ∉ I then besselProjection i.1 j t ^ 2 else 0 := by
  unfold besselWindowSpectralVariance
  rw [spectral_bernoulliVariance_eq_projectionIntervalVariance
    (besselWindowKernel I (2 * t)) (besselWindowKernel_posSemidef I (2 * t))]
  unfold projectionIntervalVariance
  change (∑ i : I, besselProjectionX i.1 i.1 (2 * t)) -
    (∑ i : I, ∑ j : I, besselProjectionX i.1 j.1 (2 * t) ^ 2) = _
  simp_rw [besselProjectionX_eq]
  simp_rw [besselProjection_diag_eq_tsum_sq]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  let f : ℤ → ℝ := fun j => besselProjection i.1 j t ^ 2
  have hs : Summable f := summable_besselProjection_sq i.1 t
  have hsplit := hs.sum_add_tsum_compl (s := I)
  have hcomp : (∑' (j : ↥((↑I : Set ℤ)ᶜ)), f j) =
      ∑' j : ℤ, if j ∉ I then f j else 0 := by
    rw [_root_.tsum_subtype (↑I : Set ℤ)ᶜ f]
    apply tsum_congr
    intro j
    by_cases hj : j ∈ I <;> simp [Set.indicator, hj]
  rw [Finset.sum_coe_sort I f]
  change (∑' j, f j) - (∑ j ∈ I, f j) = ∑' j : ℤ, if j ∉ I then f j else 0
  rw [← hcomp]
  linarith

/-- The same variance as a bilateral crossing `tsum`, exactly matching the
accepted infinite-crossing theorem. -/
theorem besselWindowSpectralVariance_eq_crossing (I : Finset ℤ) (t : ℝ) :
    besselWindowSpectralVariance I t =
      ∑' p : ℤ × ℤ, if p.1 ∈ I ∧ p.2 ∉ I then
        besselProjection p.1 p.2 t ^ 2 else 0 := by
  let rowFn : ℤ × ℤ → ℝ := fun p =>
    if p.1 ∈ I then besselProjection p.1 p.2 t ^ 2 else 0
  let crossFn : ℤ × ℤ → ℝ := fun p =>
    if p.1 ∈ I ∧ p.2 ∉ I then besselProjection p.1 p.2 t ^ 2 else 0
  have hrow : Summable rowFn := by
    apply (summable_prod_of_nonneg (fun p => by
      dsimp [rowFn]
      split_ifs <;> positivity)).2
    constructor
    · intro i
      by_cases hi : i ∈ I
      · simpa only [rowFn, if_pos hi] using summable_besselProjection_sq i t
      · simp [rowFn, hi]
    · have hsum : (fun i => ∑' j, rowFn (i, j)) =
          (fun i => if i ∈ I then besselProjection i i t else 0) := by
        funext i
        by_cases hi : i ∈ I
        · simp only [rowFn, if_pos hi]
          exact (besselProjection_diag_eq_tsum_sq i t).symm
        · simp [rowFn, hi]
      rw [hsum]
      apply summable_of_finite_support
      apply I.finite_toSet.subset
      intro i hi
      by_cases hiI : i ∈ I
      · exact hiI
      · exfalso
        apply hi
        simp [hiI]
  have hcross : Summable crossFn := by
    apply Summable.of_nonneg_of_le (g := crossFn) (f := rowFn)
    · intro p
      dsimp [crossFn]
      split_ifs <;> positivity
    · intro p
      dsimp [crossFn, rowFn]
      by_cases hi : p.1 ∈ I ∧ p.2 ∉ I
      · simp [hi]
      · simp only [hi, if_false]
        split_ifs <;> positivity
    · exact hrow
  rw [besselWindowSpectralVariance_eq_rowCrossing]
  change (∑ i : I, ∑' j : ℤ, if j ∉ I then besselProjection i.1 j t ^ 2 else 0) =
    ∑' p : ℤ × ℤ, crossFn p
  rw [hcross.tsum_prod]
  symm
  calc
    (∑' i, ∑' j, crossFn (i, j)) = ∑ i : I, ∑' j, crossFn (i.1, j) := by
      rw [tsum_eq_sum (s := I) (by
        intro i hi
        simp [crossFn, hi])]
      exact (Finset.sum_coe_sort I (fun i => ∑' j, crossFn (i, j))).symm
    _ = ∑ i : I, ∑' j : ℤ, if j ∉ I then besselProjection i.1 j t ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro i _hi
      apply tsum_congr
      intro j
      simp [crossFn, i.property]

/-- The accepted logarithmic crossing bound applies to the actual spectral
variance of every integer interval. -/
theorem besselWindowSpectralVariance_le_log
    {t : ℝ} (ht : 27 ≤ t) (a : ℤ) (h : ℕ) (hh : 1 ≤ h) :
    besselWindowSpectralVariance (Finset.Ico a (a + (h : ℤ))) t ≤
      besselArbitraryCrossingConst * (1 + Real.log ((h : ℝ) + 1)) := by
  rw [besselWindowSpectralVariance_eq_crossing]
  exact tsum_besselProjection_sq_crossing_le_log ht a h hh

end LargestTypicalDegrees.Concentration
