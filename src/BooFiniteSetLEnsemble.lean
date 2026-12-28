/-
The countable BOO L-ensemble on all finite integer subsets.

Unbalanced subsets have zero principal minor; balanced subsets are exactly the
ranked Maya defects.  Hence the accepted diagram normalization extends to all
finite subsets and defines a PMF equal to the Plancherel defect law.
-/
import BalancedMayaDefect

noncomputable section

open scoped BigOperators Matrix ENNReal Nat NNReal Classical
open Finset MeasureTheory Filter Set

namespace LargestTypicalDegrees

open Concentration PlancherelMaya

/-- Unnormalized BOO weight of an arbitrary finite integer subset. -/
noncomputable def booFiniteSetAtom (t : ℝ≥0) (S : Finset ℤ) : ℝ :=
  principalMinor (booLSiteMatrix (t : ℝ)) S

lemma booFiniteSetAtom_eq_zero_of_not_mem_range {t : ℝ≥0} {S : Finset ℤ}
    (hS : S ∉ Set.range rankedMayaDefects) : booFiniteSetAtom t S = 0 := by
  by_contra hne
  have hb := mayaSignBalanced_of_principalMinor_booLSite_ne_zero hne
  obtain ⟨Λ, hΛ⟩ := exists_rankedMayaDefects_eq_of_mayaSignBalanced S hb
  exact hS ⟨Λ, hΛ⟩

lemma booFiniteSetAtom_nonneg (t : ℝ≥0) (S : Finset ℤ) :
    0 ≤ booFiniteSetAtom t S := by
  by_cases h : booFiniteSetAtom t S = 0
  · rw [h]
  · have hb := mayaSignBalanced_of_principalMinor_booLSite_ne_zero h
    obtain ⟨Λ, hΛ⟩ := exists_rankedMayaDefects_eq_of_mayaSignBalanced S hb
    rw [← hΛ]
    exact booLAtom_nonneg t Λ

/-- **Partition function over all finite integer subsets.** -/
theorem hasSum_booFiniteSetAtom (t : ℝ≥0) :
    HasSum (booFiniteSetAtom t) (Real.exp ((t : ℝ) ^ 2)) := by
  apply (rankedMayaDefects_injective.hasSum_iff
    (f := booFiniteSetAtom t) (fun S hS => booFiniteSetAtom_eq_zero_of_not_mem_range hS)).mp
  apply (hasSum_booLAtom t).congr_fun
  intro Λ
  rfl

theorem tsum_booFiniteSetAtom (t : ℝ≥0) :
    (∑' S : Finset ℤ, booFiniteSetAtom t S) = Real.exp ((t : ℝ) ^ 2) :=
  (hasSum_booFiniteSetAtom t).tsum_eq

/-- Normalized real weight of the countable L-ensemble. -/
noncomputable def booFiniteSetRealWeight (t : ℝ≥0) (S : Finset ℤ) : ℝ :=
  Real.exp (-(t : ℝ) ^ 2) * booFiniteSetAtom t S

lemma booFiniteSetRealWeight_nonneg (t : ℝ≥0) (S : Finset ℤ) :
    0 ≤ booFiniteSetRealWeight t S :=
  mul_nonneg (Real.exp_nonneg _) (booFiniteSetAtom_nonneg t S)

theorem hasSum_booFiniteSetRealWeight (t : ℝ≥0) :
    HasSum (booFiniteSetRealWeight t) 1 := by
  have h := (hasSum_booFiniteSetAtom t).mul_left (Real.exp (-(t : ℝ) ^ 2))
  change HasSum (booFiniteSetRealWeight t)
    (Real.exp (-(t : ℝ) ^ 2) * Real.exp ((t : ℝ) ^ 2)) at h
  rw [← Real.exp_add] at h
  simpa using h

/-- **The actual countable BOO L-ensemble PMF on all finite subsets.** -/
noncomputable def booFiniteSetPMF (t : ℝ≥0) : PMF (Finset ℤ) := by
  refine ⟨fun S => ENNReal.ofReal (booFiniteSetRealWeight t S), ?_⟩
  have hs := (hasSum_booFiniteSetRealWeight t).summable
  have heq : (∑' S : Finset ℤ, ENNReal.ofReal (booFiniteSetRealWeight t S)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (booFiniteSetRealWeight_nonneg t) hs,
      (hasSum_booFiniteSetRealWeight t).tsum_eq, ENNReal.ofReal_one]
  have h := (ENNReal.summable : Summable
    (fun S : Finset ℤ => ENNReal.ofReal (booFiniteSetRealWeight t S))).hasSum
  rw [heq] at h
  exact h

@[simp] theorem booFiniteSetPMF_apply (t : ℝ≥0) (S : Finset ℤ) :
    booFiniteSetPMF t S = ENNReal.ofReal (booFiniteSetRealWeight t S) := rfl

@[simp] theorem booFiniteSetPMF_apply_toReal (t : ℝ≥0) (S : Finset ℤ) :
    (booFiniteSetPMF t S).toReal = booFiniteSetRealWeight t S :=
  ENNReal.toReal_ofReal (booFiniteSetRealWeight_nonneg t S)

/-- The all-subsets L-ensemble is exactly the Plancherel defect pushforward. -/
theorem booFiniteSetPMF_eq_paperPlancherelDefectPMF (t : ℝ≥0) :
    booFiniteSetPMF t = paperPlancherelDefectPMF t := by
  apply PMF.ext
  intro S
  by_cases hS : S ∈ Set.range rankedMayaDefects
  · obtain ⟨Λ, rfl⟩ := hS
    exact (paperPlancherelDefectPMF_apply_image t Λ).symm
  · have hzero := booFiniteSetAtom_eq_zero_of_not_mem_range (t := t) (S := S) hS
    have hpzero : paperPlancherelDefectPMF t S = 0 := by
      unfold paperPlancherelDefectPMF
      rw [PMF.map_apply]
      calc
        _ = ∑' _ : AllYoungDiagrams, (0 : ℝ≥0∞) := by
          apply tsum_congr
          intro Λ
          rw [if_neg]
          intro heq
          exact hS ⟨Λ, heq.symm⟩
        _ = 0 := tsum_zero
    rw [booFiniteSetPMF_apply, hpzero]
    simp [booFiniteSetRealWeight, hzero]

/-- Countable all-subsets form of a finite-window generating function. -/
theorem configurationGenerating_booFiniteSetWindow
    (t : ℝ≥0) (J : Finset ℤ) (z : J → ℝ) :
    configurationGenerating ((booFiniteSetPMF t).map (restrictToWindow J)) z =
      Real.exp (-(t : ℝ) ^ 2) *
        ∑' S : Finset ℤ, booFiniteSetAtom t S *
          ∏ i ∈ restrictToWindow J S, z i := by
  rw [configurationGenerating_map_countable, ← tsum_mul_left]
  apply tsum_congr
  intro S
  rw [booFiniteSetPMF_apply_toReal]
  unfold booFiniteSetRealWeight
  ring

/-- Exact all-subsets generating-series input for the BOO identification. -/
def HasBooFiniteSetGenerating (t : ℝ≥0) : Prop :=
  ∀ (J : Finset ℤ) (z : J → ℝ),
    Real.exp (-(t : ℝ) ^ 2) *
      (∑' S : Finset ℤ, booFiniteSetAtom t S *
        ∏ i ∈ restrictToWindow J S, z i) =
      (realProjectionTilt (booCorrelationWindowKernel J (t : ℝ)) z).det

/-- The all-subsets series is equivalent to the diagram-atom series. -/
theorem hasBooFiniteSetGenerating_iff_atomSeries (t : ℝ≥0) :
    HasBooFiniteSetGenerating t ↔ HasPaperBooAtomSeries t := by
  constructor
  · intro h J z
    rw [← paperPlancherelDefectGenerating_eq_atomSeries,
      ← booFiniteSetPMF_eq_paperPlancherelDefectPMF,
      configurationGenerating_booFiniteSetWindow]
    exact h J z
  · intro h J z
    rw [← configurationGenerating_booFiniteSetWindow,
      booFiniteSetPMF_eq_paperPlancherelDefectPMF,
      paperPlancherelDefectGenerating_eq_atomSeries]
    exact h J z

/-- Conditional full-law identification from the all-subsets countable
L-ensemble generating function. -/
theorem paperPlancherelMaya_toMeasure_of_finiteSetGenerating
    (t : ℝ≥0) (h : HasBooFiniteSetGenerating t) :
    (paperPlancherelMayaPMF t).toMeasure =
      (besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure :=
  paperPlancherelMaya_toMeasure_of_atomSeries t
    ((hasBooFiniteSetGenerating_iff_atomSeries t).mp h)

end LargestTypicalDegrees
