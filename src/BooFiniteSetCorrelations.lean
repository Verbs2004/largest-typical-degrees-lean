/-
Required-defect correlations of the countable BOO L-ensemble.

The remaining generating-function input is equivalent to an explicit countable
required-site series for every finite window and every required subset.
-/
import BooFiniteSetLEnsemble

noncomputable section

open scoped BigOperators Matrix ENNReal Nat NNReal Classical
open Finset MeasureTheory Filter Set

namespace LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Countable-source formula for a required-site configuration weight. -/
theorem requiredConfigurationWeight_map_countable {α : Type*}
    (p : PMF α) (f : α → Finset ι) (A : Finset ι) :
    mixedConfigurationWeight (p.map f) A ∅ =
      ∑' a, if A ⊆ f a then (p a).toReal else 0 := by
  classical
  have hp : Summable (fun a => (p a).toReal) :=
    (ENNReal.hasSum_toReal (PMF.tsum_coe_ne_top p)).summable
  have hreal (s : Finset ι) :
      ((∑' a, if s = f a then p a else 0)).toReal =
        ∑' a, if s = f a then (p a).toReal else 0 := by
    rw [ENNReal.tsum_toReal_eq]
    · apply tsum_congr
      intro a
      by_cases h : s = f a <;> simp [h]
    · intro a
      by_cases h : s = f a <;> simp [h, p.apply_ne_top]
  have hs (s : Finset ι) : Summable (fun a =>
      if s = f a then (if A ⊆ s then (p a).toReal else 0) else 0) := by
    apply Summable.of_nonneg_of_le (fun a => by positivity) (fun a => ?_) hp
    by_cases h : s = f a
    · subst s
      by_cases hA : A ⊆ f a <;> simp [hA]
    · simp [h]
  unfold mixedConfigurationWeight
  simp only [Finset.disjoint_empty_right, and_true]
  calc
    (∑ s : Finset ι, if A ⊆ s then configurationWeight (p.map f) s else 0) =
        ∑ s : Finset ι, if A ⊆ s then
          (∑' a, if s = f a then (p a).toReal else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro s hs'
      by_cases hA : A ⊆ s
      · simp only [hA, if_pos]
        unfold configurationWeight
        rw [PMF.map_apply]
        convert hreal s using 1
        apply congrArg ENNReal.toReal
        apply tsum_congr
        intro a
        congr
      · simp [hA]
    _ = ∑ s : Finset ι, ∑' a,
        if s = f a then (if A ⊆ s then (p a).toReal else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro s hs'
      by_cases hA : A ⊆ s <;> simp [hA]
    _ = ∑' a, ∑ s : Finset ι,
        if s = f a then (if A ⊆ s then (p a).toReal else 0) else 0 := by
      symm
      apply Summable.tsum_finsetSum
      intro s hs'
      exact hs s
    _ = _ := by
      apply tsum_congr
      intro a
      simp

end LargestTypicalDegrees.Concentration

namespace LargestTypicalDegrees

open Concentration PlancherelMaya

/-- Required-defect probability as an explicit all-subsets BOO atom series. -/
theorem required_booFiniteSetWindow_eq_atomSeries
    (t : ℝ≥0) (J : Finset ℤ) (A : Finset J) :
    mixedConfigurationWeight ((booFiniteSetPMF t).map (restrictToWindow J)) A ∅ =
      Real.exp (-(t : ℝ) ^ 2) *
        ∑' S : Finset ℤ, if A ⊆ restrictToWindow J S then booFiniteSetAtom t S else 0 := by
  rw [requiredConfigurationWeight_map_countable, ← tsum_mul_left]
  apply tsum_congr
  intro S
  rw [booFiniteSetPMF_apply_toReal]
  by_cases hA : A ⊆ restrictToWindow J S <;>
    simp [booFiniteSetRealWeight, hA]

/-- Exact required-correlation input for the BOO law identification. -/
def HasBooFiniteSetRequiredCorrelations (t : ℝ≥0) : Prop :=
  ∀ (J : Finset ℤ) (A : Finset J),
    Real.exp (-(t : ℝ) ^ 2) *
      (∑' S : Finset ℤ, if A ⊆ restrictToWindow J S then booFiniteSetAtom t S else 0) =
      principalMinor (booCorrelationWindowKernel J (t : ℝ)) A

/-- Window generating determinants and required-defect correlations are two
forms of the same missing theorem. -/
theorem hasBooFiniteSetGenerating_iff_requiredCorrelations (t : ℝ≥0) :
    HasBooFiniteSetGenerating t ↔ HasBooFiniteSetRequiredCorrelations t := by
  let hgen : Prop := ∀ J : Finset ℤ,
    HasProjectionGenerating ((booFiniteSetPMF t).map (restrictToWindow J))
      (booCorrelationWindowKernel J (t : ℝ))
  have hequiv : HasBooFiniteSetGenerating t ↔ hgen := by
    constructor
    · intro h J z
      rw [configurationGenerating_booFiniteSetWindow]
      exact h J z
    · intro h J z
      rw [← configurationGenerating_booFiniteSetWindow]
      exact h J z
  rw [hequiv]
  constructor
  · intro h J A
    rw [← required_booFiniteSetWindow_eq_atomSeries]
    exact mixedConfigurationWeight_eq_principalMinor (h J) A
  · intro h J
    apply hasProjectionGenerating_of_required_eq_principalMinor
    intro A
    rw [required_booFiniteSetWindow_eq_atomSeries]
    exact h J A

/-- Conditional full-law transport from required-defect correlations. -/
theorem paperPlancherelMaya_toMeasure_of_requiredCorrelations
    (t : ℝ≥0) (h : HasBooFiniteSetRequiredCorrelations t) :
    (paperPlancherelMayaPMF t).toMeasure =
      (besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure :=
  paperPlancherelMaya_toMeasure_of_finiteSetGenerating t
    ((hasBooFiniteSetGenerating_iff_requiredCorrelations t).mpr h)

end LargestTypicalDegrees
