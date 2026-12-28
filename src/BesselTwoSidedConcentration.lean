/-
Two-sided rescaled concentration for an actual finite Bessel-window law.
-/
import BesselWindowRankCNA

noncomputable section

open scoped BigOperators Matrix ENNReal NNReal Nat Classical
open Finset MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees

open Concentration
open Concentration.Phase6
open Concentration.Phase7

/-- Two-sided concentration for a bounded functional whose one-jump sensitivity
is at most `L`.  The strict deviation event is a subset of the two non-strict
one-sided events after dividing the functional and the deviation by `L`. -/
theorem besselWindow_measureReal_abs_sub_integral_lt_le_six_mul_exp
    (I : Finset ℤ) (x : ℝ)
    {mI : MeasurableSpace (Finset I)} [MeasurableSingletonClass (Finset I)]
    [StandardBorelSpace (Finset I)]
    [MeasurableSpace (Finset (Option I))]
    [MeasurableSingletonClass (Finset (Option I))]
    {f : Finset I → ℝ} (hf : Measurable[mI] f)
    {B : ℝ} (hB : ∀ S, |f S| ≤ B)
    {L : ℝ} (hL : 0 < L)
    (hfLip : ∀ S T, CoversByOne S T → |f S - f T| ≤ L)
    (hμ : 0 < totalCountMean (besselWindowPMF I x))
    {W : ℝ} (hW : 0 ≤ W) :
    (besselWindowPMF I x).toMeasure.real
        {S | W < |f S - (∫ T, f T ∂(besselWindowPMF I x).toMeasure)|} ≤
      6 * Real.exp (-(W / L) ^ 2 /
        (16 * (W / L + 2 * totalCountMean (besselWindowPMF I x)))) := by
  let ν := (besselWindowPMF I x).toMeasure
  let μ := totalCountMean (besselWindowPMF I x)
  let g : Finset I → ℝ := fun S => f S / L
  let a : ℝ := W / L
  have ha : 0 ≤ a := div_nonneg hW hL.le
  have hg : Measurable[mI] g := hf.div_const L
  have hgB : ∀ S, |g S| ≤ B / L := by
    intro S
    dsimp [g]
    rw [abs_div, abs_of_pos hL]
    exact (div_le_div_iff_of_pos_right hL).2 (hB S)
  have hgLip : ∀ S T, CoversByOne S T → |g S - g T| ≤ 1 := by
    intro S T hST
    dsimp [g]
    rw [← sub_div, abs_div, abs_of_pos hL, div_le_one hL]
    exact hfLip S T hST
  have hup : ν.real {S | a ≤ g S - (∫ T, g T ∂ν)} ≤
      3 * Real.exp (-a ^ 2 / (16 * (a + 2 * μ))) := by
    exact besselWindow_measureReal_largeDeviation_le_three_mul_exp
      I x hg hgB hgLip hμ ha
  have hgnegLip : ∀ S T, CoversByOne S T →
      |(fun U => -g U) S - (fun U => -g U) T| ≤ 1 := by
    intro S T hST
    dsimp
    rw [show -g S - -g T = -(g S - g T) by ring, abs_neg]
    exact hgLip S T hST
  have hdown : ν.real {S | a ≤ -g S - (∫ T, -g T ∂ν)} ≤
      3 * Real.exp (-a ^ 2 / (16 * (a + 2 * μ))) := by
    exact besselWindow_measureReal_largeDeviation_le_three_mul_exp
      (f := fun S => -g S) (B := B / L) (a := a)
      I x hg.neg (fun S => by simpa only [abs_neg] using hgB S) hgnegLip hμ ha
  have hsubset : {S | W < |f S - (∫ T, f T ∂ν)|} ⊆
      {S | a ≤ g S - (∫ T, g T ∂ν)} ∪
        {S | a ≤ -g S - (∫ T, -g T ∂ν)} := by
    intro S hS
    have habs : |g S - (∫ T, g T ∂ν)| = |f S - (∫ T, f T ∂ν)| / L := by
      dsimp [g]
      rw [integral_div, ← sub_div, abs_div, abs_of_pos hL]
    have hdev : a < |g S - (∫ T, g T ∂ν)| := by
      rw [habs]
      exact (div_lt_div_iff_of_pos_right hL).2 hS
    by_cases hz : 0 ≤ g S - (∫ T, g T ∂ν)
    · left
      rw [abs_of_nonneg hz] at hdev
      exact hdev.le
    · right
      have hz' : g S - (∫ T, g T ∂ν) < 0 := lt_of_not_ge hz
      rw [abs_of_neg hz'] at hdev
      change a ≤ -g S - (∫ T, -g T ∂ν)
      rw [integral_neg]
      linarith
  calc
    ν.real {S | W < |f S - (∫ T, f T ∂ν)|} ≤
        ν.real ({S | a ≤ g S - (∫ T, g T ∂ν)} ∪
          {S | a ≤ -g S - (∫ T, -g T ∂ν)}) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ ν.real {S | a ≤ g S - (∫ T, g T ∂ν)} +
        ν.real {S | a ≤ -g S - (∫ T, -g T ∂ν)} := measureReal_union_le _ _
    _ ≤ 3 * Real.exp (-a ^ 2 / (16 * (a + 2 * μ))) +
        3 * Real.exp (-a ^ 2 / (16 * (a + 2 * μ))) := add_le_add hup hdown
    _ = 6 * Real.exp (-a ^ 2 / (16 * (a + 2 * μ))) := by ring

end LargestTypicalDegrees
