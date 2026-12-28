import BooGeneratingApproximation

/-!
# Global BOO mixed correlations and finite-window laws

Avoidance probabilities are zero--one specializations of the global generating
function.  Induction on required sites identifies every mixed correlation.
The same global sums evaluate the restricted Plancherel defect law.
-/

noncomputable section

open scoped BigOperators Matrix ENNReal Topology Nat NNReal
open Finset Filter MeasureTheory

namespace LargestTypicalDegrees

open Concentration PlancherelMaya

/-- Mixed required/avoided weight of the countable BOO law on a window. -/
noncomputable def booGlobalMixedWeight (t : ℝ≥0) (I : Finset ℤ) (A B : Finset I) : ℝ :=
  ∑' S : Finset ℤ, if A ⊆ globalWindowRestriction I S ∧
      Disjoint (globalWindowRestriction I S) B then booGlobalRealWeight t S else 0

lemma summable_booGlobalRealWeight_ite (t : ℝ≥0) (P : Finset ℤ → Prop)
    [DecidablePred P] :
    Summable (fun S => if P S then booGlobalRealWeight t S else 0) := by
  classical
  apply Summable.of_norm_bounded (summable_booGlobalRealWeight t)
  intro S
  by_cases h : P S
  · simp [h, abs_of_nonneg (booGlobalRealWeight_nonneg t S)]
  · simp [h, booGlobalRealWeight_nonneg]

lemma summable_booGlobalMixedWeight (t : ℝ≥0) (I : Finset ℤ) (A B : Finset I) :
    Summable (fun S : Finset ℤ => if A ⊆ globalWindowRestriction I S ∧
      Disjoint (globalWindowRestriction I S) B then booGlobalRealWeight t S else 0) :=
  summable_booGlobalRealWeight_ite t _

/-- Zero--one avoidance specialization of the global generating function. -/
theorem booGlobalGenerating_avoid (t : ℝ≥0) (I : Finset ℤ) (B : Finset I) :
    (∑' S : Finset ℤ, booGlobalRealWeight t S *
      ∏ j ∈ S, globalExtendWindowVariables I (fun i => if i ∈ B then (0 : ℝ) else 1) j) =
      booGlobalMixedWeight t I ∅ B := by
  unfold booGlobalMixedWeight
  apply tsum_congr
  intro S
  rw [← prod_globalWindowRestriction, prod_zeroOne_eq_indicator]
  by_cases h : Disjoint (globalWindowRestriction I S) B <;> simp [h]

/-- Insertion recursion for global mixed BOO weights. -/
theorem booGlobalMixedWeight_insert_left (t : ℝ≥0) (I : Finset ℤ)
    (a : I) (A B : Finset I) :
    booGlobalMixedWeight t I (insert a A) B =
      booGlobalMixedWeight t I A B - booGlobalMixedWeight t I A (insert a B) := by
  classical
  unfold booGlobalMixedWeight
  trans ∑' S : Finset ℤ,
    ((if A ⊆ globalWindowRestriction I S ∧
        Disjoint (globalWindowRestriction I S) B then booGlobalRealWeight t S else 0) -
      (if A ⊆ globalWindowRestriction I S ∧
        Disjoint (globalWindowRestriction I S) (insert a B) then booGlobalRealWeight t S else 0))
  · apply tsum_congr
    intro S
    by_cases hAs : A ⊆ globalWindowRestriction I S
    · by_cases hsB : Disjoint (globalWindowRestriction I S) B
      · by_cases has : a ∈ globalWindowRestriction I S
        · have hins : insert a A ⊆ globalWindowRestriction I S :=
            Finset.insert_subset_iff.mpr ⟨has, hAs⟩
          have hnot : ¬ Disjoint (globalWindowRestriction I S) (insert a B) := by
            rw [Finset.not_disjoint_iff]
            exact ⟨a, has, Finset.mem_insert_self a B⟩
          simp [hAs, hsB, hins, hnot]
        · have hnotins : ¬ insert a A ⊆ globalWindowRestriction I S := by
            intro h
            exact has (h (Finset.mem_insert_self a A))
          have hdisins : Disjoint (globalWindowRestriction I S) (insert a B) := by
            simp [Finset.disjoint_insert_right, has, hsB]
          simp [hAs, hsB, hnotins, hdisins]
      · have hdisins : ¬ Disjoint (globalWindowRestriction I S) (insert a B) := by
          intro h
          exact hsB (h.mono_right (Finset.subset_insert a B))
        simp [hAs, hsB, hdisins]
    · have hnotins : ¬ insert a A ⊆ globalWindowRestriction I S := by
        intro h
        exact hAs ((Finset.insert_subset_iff.mp h).2)
      simp [hAs, hnotins]
  · exact (summable_booGlobalRealWeight_ite t
      (fun S => A ⊆ globalWindowRestriction I S ∧
        Disjoint (globalWindowRestriction I S) B)).tsum_sub
      (summable_booGlobalRealWeight_ite t
        (fun S => A ⊆ globalWindowRestriction I S ∧
          Disjoint (globalWindowRestriction I S) (insert a B)))

/-- **Every global BOO mixed correlation is a resolvent determinant.** -/
theorem booGlobalMixedWeight_eq_det (t : ℝ≥0) (I : Finset ℤ) :
    ∀ (A B : Finset I), Disjoint A B →
      booGlobalMixedWeight t I A B =
        (projectionCorrelationMatrix (booCorrelationWindowKernelApprox (t : ℝ) I) A B).det := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
      intro B hAB
      have h := booGlobalGenerating_eq_det t I (fun i => if i ∈ B then (0 : ℝ) else 1)
      rw [booGlobalGenerating_avoid, realProjectionTilt_zeroOne] at h
      exact h
  | @insert a A ha ih =>
      intro B hdis
      have haB : a ∉ B := by
        exact Finset.disjoint_left.mp hdis (Finset.mem_insert_self a A)
      have hAB : Disjoint A B := hdis.mono_left (Finset.subset_insert a A)
      have hAins : Disjoint A (insert a B) := by
        simp [Finset.disjoint_insert_right, ha, hAB]
      rw [booGlobalMixedWeight_insert_left, ih B hAB, ih (insert a B) hAins]
      have hdet := det_projectionCorrelationMatrix_insert_left
        (booCorrelationWindowKernelApprox (t : ℝ) I) ha haB
      linarith

/-- The actual Plancherel defect law restricted to a finite coordinate window. -/
noncomputable def paperBooWindowPMF (t : ℝ≥0) (I : Finset ℤ) : PMF (Finset I) :=
  (paperBooDefectPMF t).map (globalWindowRestriction I)

/-- Mixed correlations of the actual restricted Plancherel defect law. -/
theorem pmfMeasureReal_mixed_paperBooWindow (t : ℝ≥0) (I : Finset ℤ)
    [MeasurableSpace (Finset I)] [MeasurableSingletonClass (Finset I)]
    {A B : Finset I} (hAB : Disjoint A B) :
    (paperBooWindowPMF t I).toMeasure.real {s | A ⊆ s ∧ Disjoint s B} =
      (projectionCorrelationMatrix (booCorrelationWindowKernelApprox (t : ℝ) I) A B).det := by
  unfold paperBooWindowPMF
  rw [measureReal_def, PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete
    (Set.toFinite _).measurableSet]
  change (paperBooDefectPMF t).toMeasure.real
    {S | A ⊆ globalWindowRestriction I S ∧ Disjoint (globalWindowRestriction I S) B} = _
  rw [measureReal_def, PMF.toMeasure_apply_eq_tsum, ENNReal.tsum_toReal_eq]
  · rw [paperBooDefectPMF_eq_booCountableLEnsemble]
    rw [← booGlobalMixedWeight_eq_det t I A B hAB]
    unfold booGlobalMixedWeight
    apply tsum_congr
    intro S
    by_cases h : A ⊆ globalWindowRestriction I S ∧
      Disjoint (globalWindowRestriction I S) B <;>
      simp [Set.indicator, h, booGlobalRealWeight_nonneg]
  · intro S
    by_cases h : A ⊆ globalWindowRestriction I S ∧
      Disjoint (globalWindowRestriction I S) B <;>
      simp [Set.indicator, h, (paperBooDefectPMF t).apply_ne_top]

end LargestTypicalDegrees
