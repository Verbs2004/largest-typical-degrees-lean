import BooMixedGlobal
import DeterminantalComplement

/-!
# Gauge equivalence of BOO and Bessel defect kernels

The BOO resolvent and the vacuum-complemented Bessel projection differ only by
conjugation with the diagonal signs `booEpsilon`.  Such a gauge preserves every
mixed correlation determinant, hence every finite-window configuration law.
-/

noncomputable section

open scoped BigOperators Matrix ENNReal Topology Nat NNReal
open Finset Filter MeasureTheory

namespace LargestTypicalDegrees

open Concentration PlancherelMaya

/-- The Bessel vacuum-defect kernel is the diagonal gauge of BOO's resolvent. -/
theorem besselDefectKernel_eq_gauge_booCorrelationWindow (t : ℝ) (I : Finset ℤ)
    (i j : I) :
    besselDefectKernel I (2 * t) i j =
      booEpsilon i.1 * booEpsilon j.1 * booCorrelationWindowKernelApprox t I i j := by
  simp only [besselDefectKernel, complementKernel, vacuumWindow, besselWindowKernel,
    booCorrelationWindowKernelApprox, booCorrelationMatrix, Matrix.submatrix, Matrix.of_apply,
    Matrix.sub_apply, Matrix.one_apply, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.refl_apply]
  by_cases hij : i = j
  · subst j
    by_cases hi : 0 ≤ i.1
    · have hiN : ¬ i.1 < 0 := not_lt_of_ge hi
      simp only [hi, hiN, if_pos, if_neg]
      change besselProjectionX i.1 i.1 (2 * t) =
        booEpsilon i.1 * booEpsilon i.1 * booCorrelationSite t i.1 i.1
      simp [booCorrelationSite, booEpsilon, hi]
      exact besselProjectionX_eq _ _ _
    · have hiN : i.1 < 0 := lt_of_not_ge hi
      simp only [hi, hiN, if_pos, if_neg]
      change 1 - besselProjectionX i.1 i.1 (2 * t) =
        booEpsilon i.1 * booEpsilon i.1 * booCorrelationSite t i.1 i.1
      simp only [booCorrelationSite, if_pos, hi, if_neg, besselProjectionX_eq]
      ring_nf
      simp [booEpsilon_sq]
  · have hv : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    by_cases hi : 0 ≤ i.1
    · have hiN : ¬ i.1 < 0 := not_lt_of_ge hi
      simp only [hi, hiN, if_pos, if_neg]
      change besselProjectionX i.1 j.1 (2 * t) =
        booEpsilon i.1 * booEpsilon j.1 * booCorrelationSite t i.1 j.1
      simp only [booCorrelationSite, if_neg hv, hi, if_pos, besselProjectionX_eq]
      ring_nf
      simp [booEpsilon_sq]
    · have hiN : i.1 < 0 := lt_of_not_ge hi
      simp only [hi, hiN, hij, if_pos, if_neg, if_false, zero_sub]
      change -besselProjectionX i.1 j.1 (2 * t) =
        booEpsilon i.1 * booEpsilon j.1 * booCorrelationSite t i.1 j.1
      simp only [booCorrelationSite, if_neg hv, hi, if_neg, besselProjectionX_eq]
      ring_nf
      simp [booEpsilon_sq]

/-- Entry formula for a mixed correlation matrix. -/
lemma projectionCorrelationMatrix_apply {I : Finset ℤ} (K : Matrix I I ℝ)
    (A B : Finset I) (i j : I) :
    projectionCorrelationMatrix K A B i j =
      if i ∈ A then K i j else if i ∈ B then (1 - K) i j else (1 : Matrix I I ℝ) i j := by
  by_cases hiA : i ∈ A
  · simp only [projectionCorrelationMatrix, Matrix.of_apply, Finset.piecewise, hiA,
      if_pos, Matrix.row_apply]
  · by_cases hiB : i ∈ B
    · simp only [projectionCorrelationMatrix, Matrix.of_apply, Finset.piecewise, hiA, hiB,
        if_neg, if_pos, if_false, Matrix.row_apply, Matrix.sub_apply]
    · simp only [projectionCorrelationMatrix, Matrix.of_apply, Finset.piecewise, hiA, hiB,
        if_neg, if_false, Matrix.row_apply]

/-- Diagonal gauge of a matrix complement, entry by entry. -/
lemma one_sub_booEpsilon_mul_entry {I : Finset ℤ} (K : Matrix I I ℝ) (i j : I) :
    ((1 : Matrix I I ℝ) - Matrix.of (fun i j => booEpsilon i.1 * booEpsilon j.1 * K i j)) i j =
      booEpsilon i.1 * (1 - K) i j * booEpsilon j.1 := by
  calc
    ((1 : Matrix I I ℝ) - Matrix.of (fun i j => booEpsilon i.1 * booEpsilon j.1 * K i j)) i j =
        (1 : Matrix I I ℝ) i j - booEpsilon i.1 * booEpsilon j.1 * K i j := by
      simp only [Matrix.sub_apply, Matrix.of_apply]
    _ = booEpsilon i.1 * (1 - K) i j * booEpsilon j.1 := by
      by_cases hij : i = j
      · subst j
        simp only [Matrix.one_apply, if_pos, Matrix.sub_apply]
        ring_nf
        simp [booEpsilon_sq]
      · simp only [Matrix.one_apply, if_neg hij, Matrix.sub_apply]
        ring

/-- Diagonal gauge of the identity matrix, entry by entry. -/
lemma one_booEpsilon_entry {I : Finset ℤ} (i j : I) :
    (1 : Matrix I I ℝ) i j = booEpsilon i.1 * (1 : Matrix I I ℝ) i j * booEpsilon j.1 := by
  by_cases hij : i = j
  · subst j
    simp only [Matrix.one_apply, if_pos]
    simpa [pow_two] using (booEpsilon_sq i.1).symm
  · simp only [Matrix.one_apply, if_neg hij]
    ring

/-- Diagonal sign conjugation of a mixed correlation matrix. -/
lemma projectionCorrelationMatrix_booEpsilon_gauge {I : Finset ℤ}
    (K : Matrix I I ℝ) (A B : Finset I) :
    projectionCorrelationMatrix
      (fun i j => booEpsilon i.1 * booEpsilon j.1 * K i j) A B =
        Matrix.diagonal (fun i : I => booEpsilon i.1) *
          projectionCorrelationMatrix K A B * Matrix.diagonal (fun i : I => booEpsilon i.1) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul,
    projectionCorrelationMatrix_apply
      (fun i j => booEpsilon i.1 * booEpsilon j.1 * K i j) A B i j,
    projectionCorrelationMatrix_apply K A B i j]
  by_cases hiA : i ∈ A
  · simp [hiA]
    ring
  · by_cases hiB : i ∈ B
    · simp only [hiA, hiB, if_false, if_true]
      exact one_sub_booEpsilon_mul_entry K i j
    · simp only [hiA, hiB, if_false]
      exact one_booEpsilon_entry i j

/-- BOO's diagonal gauge preserves all mixed correlation determinants. -/
theorem det_projectionCorrelationMatrix_booEpsilon {I : Finset ℤ}
    (K : Matrix I I ℝ) (A B : Finset I) :
    (projectionCorrelationMatrix
      (fun i j => booEpsilon i.1 * booEpsilon j.1 * K i j) A B).det =
        (projectionCorrelationMatrix K A B).det := by
  rw [projectionCorrelationMatrix_booEpsilon_gauge, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal]
  have hprod : (∏ i : I, booEpsilon i.1) * (∏ i : I, booEpsilon i.1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i hi
    simpa [pow_two] using booEpsilon_sq i.1
  calc
    (∏ i : I, booEpsilon i.1) * (projectionCorrelationMatrix K A B).det *
        (∏ i : I, booEpsilon i.1) =
      ((∏ i : I, booEpsilon i.1) * (∏ i : I, booEpsilon i.1)) *
        (projectionCorrelationMatrix K A B).det := by ring
    _ = (projectionCorrelationMatrix K A B).det := by rw [hprod, one_mul]

/-- Restricted Plancherel defects have the Bessel defect mixed correlations. -/
theorem pmfMeasureReal_mixed_paperBooWindow_bessel (t : ℝ≥0) (I : Finset ℤ)
    [MeasurableSpace (Finset I)] [MeasurableSingletonClass (Finset I)]
    {A B : Finset I} (hAB : Disjoint A B) :
    (paperBooWindowPMF t I).toMeasure.real {s | A ⊆ s ∧ Disjoint s B} =
      (projectionCorrelationMatrix (besselDefectKernel I (2 * (t : ℝ))) A B).det := by
  rw [pmfMeasureReal_mixed_paperBooWindow t I hAB]
  have hK : besselDefectKernel I (2 * (t : ℝ)) =
      (fun i j => booEpsilon i.1 * booEpsilon j.1 *
        booCorrelationWindowKernelApprox (t : ℝ) I i j) := by
    ext i j
    exact besselDefectKernel_eq_gauge_booCorrelationWindow (t : ℝ) I i j
  rw [hK]
  exact (det_projectionCorrelationMatrix_booEpsilon
    (booCorrelationWindowKernelApprox (t : ℝ) I) A B).symm

/-- Exact-configuration mixed event used for PMF uniqueness. -/
lemma mixedEvent_self_compl {I : Finset ℤ} (S : Finset I) :
    {T : Finset I | S ⊆ T ∧ Disjoint T Sᶜ} = {S} := by
  ext T
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hS, hT⟩
    apply Finset.Subset.antisymm ?_ hS
    intro i hiT
    by_contra hiS
    exact Finset.disjoint_left.mp hT hiT (Finset.mem_compl.mpr hiS)
  · intro h
    subst T
    exact ⟨Finset.Subset.rfl, disjoint_compl_right⟩

/-- **The restricted Plancherel defect law is the Bessel defect law.** -/
theorem paperBooWindowPMF_eq_besselDefectWindowPMF (t : ℝ≥0) (I : Finset ℤ) :
    paperBooWindowPMF t I = besselDefectWindowPMF I (2 * (t : ℝ)) := by
  apply PMF.ext
  intro S
  apply (ENNReal.toReal_eq_toReal_iff'
    ((paperBooWindowPMF t I).apply_ne_top S)
    ((besselDefectWindowPMF I (2 * (t : ℝ))).apply_ne_top S)).mp
  have hp := pmfMeasureReal_mixed_paperBooWindow_bessel t I
    (A := S) (B := Sᶜ) disjoint_compl_right
  have hq := pmfMeasureReal_mixed_besselDefect I (2 * (t : ℝ))
    (A := S) (B := Sᶜ) disjoint_compl_right
  rw [mixedEvent_self_compl, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton S)] at hp
  rw [mixedEvent_self_compl, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton S)] at hq
  exact hp.trans hq.symm

end LargestTypicalDegrees
