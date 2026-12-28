/-
Countable configuration generating functions for Plancherel vacuum defects.

The PMF-map formula is unconditional: finite fibers are dominated by the
summable real PMF masses, so the finite target sum can be interchanged with the
countable source sum.  The BOO atom evaluation is then stated exactly and is
proved equivalent to the defect generating property used for law transport.
-/
import PlancherelDefectTransport

noncomputable section

open scoped BigOperators Matrix ENNReal Nat NNReal Classical
open Finset MeasureTheory Filter Set

namespace LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Countable-source version of `configurationGenerating_map`. -/
theorem configurationGenerating_map_countable {α : Type*}
    (p : PMF α) (f : α → Finset ι) (z : ι → ℝ) :
    configurationGenerating (p.map f) z =
      ∑' a, (p a).toReal * ∏ i ∈ f a, z i := by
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
      (if s = f a then (p a).toReal else 0) * ∏ i ∈ s, z i) := by
    apply Summable.mul_right
    apply Summable.of_nonneg_of_le (fun a => by positivity) (fun a => ?_) hp
    by_cases h : s = f a
    · simp [h]
    · simp [h]
  unfold configurationGenerating
  calc
    (∑ s : Finset ι, configurationWeight (p.map f) s * ∏ i ∈ s, z i) =
        ∑ s : Finset ι, (∑' a, if s = f a then (p a).toReal else 0) *
          ∏ i ∈ s, z i := by
      apply Finset.sum_congr rfl
      intro s hs'
      congr 1
      unfold configurationWeight
      rw [PMF.map_apply]
      convert hreal s using 1
      apply congrArg ENNReal.toReal
      apply tsum_congr
      intro a
      congr
    _ = ∑ s : Finset ι, ∑' a, (if s = f a then (p a).toReal else 0) *
        ∏ i ∈ s, z i := by
      apply Finset.sum_congr rfl
      intro s hs'
      rw [tsum_mul_right]
    _ = ∑' a, ∑ s : Finset ι, (if s = f a then (p a).toReal else 0) *
          ∏ i ∈ s, z i := by
      symm
      apply Summable.tsum_finsetSum
      intro s hs'
      exact hs s
    _ = _ := by
      apply tsum_congr
      intro a
      simp

end LargestTypicalDegrees.Concentration

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees Concentration

lemma poissonizedPlancherelPMF_toReal_eq_booLAtom (t : ℝ≥0) (Λ : AllYoungDiagrams) :
    (poissonizedPlancherelPMF (t ^ 2) Λ).toReal =
      Real.exp (-(t : ℝ) ^ 2) * booLAtom t Λ := by
  obtain ⟨n, μ⟩ := Λ
  rw [← poissonizedPlancherelMayaPMF_apply_image,
    poissonizedPlancherelMayaPMF_apply_image_eq_booL]
  exact ENNReal.toReal_ofReal
    (mul_nonneg (Real.exp_nonneg _) (booLAtom_nonneg t ⟨n, μ⟩))

/-- The finite-window Plancherel defect generating function as an explicit
countable BOO-atom series. -/
theorem paperPlancherelDefectGenerating_eq_atomSeries
    (t : ℝ≥0) (J : Finset ℤ) (z : J → ℝ) :
    configurationGenerating
      ((paperPlancherelDefectPMF t).map (restrictToWindow J)) z =
      Real.exp (-(t : ℝ) ^ 2) *
        ∑' Λ : AllYoungDiagrams, booLAtom t Λ *
          ∏ i ∈ restrictToWindow J (rankedMayaDefects Λ), z i := by
  have hmap : (paperPlancherelDefectPMF t).map (restrictToWindow J) =
      (poissonizedPlancherelPMF (t ^ 2)).map
        (fun Λ => restrictToWindow J (rankedMayaDefects Λ)) := by
    unfold paperPlancherelDefectPMF
    rw [PMF.map_comp]
    rfl
  rw [hmap, configurationGenerating_map_countable, ← tsum_mul_left]
  apply tsum_congr
  intro Λ
  rw [poissonizedPlancherelPMF_toReal_eq_booLAtom]
  ring

/-- Exact BOO-atom series form of the remaining positive-`t` input. -/
def HasPaperBooAtomSeries (t : ℝ≥0) : Prop :=
  ∀ (J : Finset ℤ) (z : J → ℝ),
    Real.exp (-(t : ℝ) ^ 2) *
      (∑' Λ : AllYoungDiagrams, booLAtom t Λ *
        ∏ i ∈ restrictToWindow J (rankedMayaDefects Λ), z i) =
      (realProjectionTilt (booCorrelationWindowKernel J (t : ℝ)) z).det

/-- The atom-series evaluation and the defect generating property are exactly
the same missing theorem, with no extra hypotheses hidden in either side. -/
theorem hasPaperBooDefectGenerating_iff_atomSeries (t : ℝ≥0) :
    HasPaperBooDefectGenerating t ↔ HasPaperBooAtomSeries t := by
  constructor
  · intro h J z
    rw [← paperPlancherelDefectGenerating_eq_atomSeries]
    exact h J z
  · intro h J z
    rw [paperPlancherelDefectGenerating_eq_atomSeries]
    exact h J z

/-- Conditional full-law transport from the explicit BOO-atom series. -/
theorem paperPlancherelMaya_toMeasure_of_atomSeries
    (t : ℝ≥0) (h : HasPaperBooAtomSeries t) :
    (paperPlancherelMayaPMF t).toMeasure =
      (besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure :=
  paperPlancherelMaya_toMeasure_of_defectGenerating t
    ((hasPaperBooDefectGenerating_iff_atomSeries t).mpr h)

end LargestTypicalDegrees.PlancherelMaya
