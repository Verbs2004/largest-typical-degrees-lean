/-
Umbrella and asymptotic-notation forms of the leading Bessel package.

This is the stationary-phase part of TeX Lemma `mean`, not a claim that the
paper's three main theorems are complete or integrated.
-/
import BesselWeightedAsymptotic

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory Asymptotics

namespace LargestTypicalDegrees

/-- `J₀` has its actual leading cosine formula with `O(a⁻³/²)` error. -/
theorem isBigO_besselJ_zero_sub_leading :
    (fun a : ℝ => besselJ 0 a - Real.sqrt (2 / (Real.pi * a)) *
      Real.cos (a - Real.pi / 4)) =O[atTop]
      (fun a : ℝ => 1 / (a * Real.sqrt a)) := by
  obtain ⟨C, hC, h⟩ := besselJ_zero_leading_bigO
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hden : 0 < a * Real.sqrt a := by positivity
  simpa only [Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hden), mul_one_div] using h a ha

/-- `J₁` has its actual leading sine formula with `O(a⁻³/²)` error. -/
theorem isBigO_besselJ_one_sub_leading :
    (fun a : ℝ => besselJ 1 a - Real.sqrt (2 / (Real.pi * a)) *
      Real.sin (a - Real.pi / 4)) =O[atTop]
      (fun a : ℝ => 1 / (a * Real.sqrt a)) := by
  obtain ⟨C, hC, h⟩ := besselJ_one_leading_bigO
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hden : 0 < a * Real.sqrt a := by positivity
  simpa only [Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hden), mul_one_div] using h a ha

/-- The exact weighted Bessel-square sum is `a / π + O(1)`. -/
theorem isBigO_besselT0_sub_div_pi :
    (fun a : ℝ => besselT0 a - a / Real.pi) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := besselT0_sub_pi_leading
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
  simpa only [Real.norm_eq_abs, norm_one, mul_one] using h a ha

end LargestTypicalDegrees
