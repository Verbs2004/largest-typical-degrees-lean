/- Full near-window endpoint bounds, including sites just outside the support. -/
import EndpointBounds

open scoped BigOperators Topology Real
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- Intersecting an interval integral with a larger interval on whose two
outer sides the integrand vanishes requires no integrability hypothesis. -/
theorem intervalIntegral_eq_clipped_of_eq_zero {f : ℝ → ℝ} {p q L U : ℝ}
    (hpq : p ≤ q) (_hLU : L ≤ U) (hab : max p L ≤ min q U)
    (hfL : ∀ y, y ≤ L → f y = 0) (hfU : ∀ y, U ≤ y → f y = 0) :
    (∫ y in p..q, f y) = ∫ y in max p L..min q U, f y := by
  rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hab,
    ← MeasureTheory.integral_indicator measurableSet_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with y
  by_cases hn : y ∈ Set.Ioc p q
  · by_cases hc : y ∈ Set.Ioc (max p L) (min q U)
    · simp [Set.indicator_of_mem hn, Set.indicator_of_mem hc]
    · have hf : f y = 0 := by
        have hn' : p < y ∧ y ≤ q := hn
        have hc' : y ≤ max p L ∨ min q U < y := by
          simpa only [Set.mem_Ioc, not_and_or, not_lt, not_le] using hc
        rcases hc' with hya | hyb
        · apply hfL y
          have hpL : p ≤ L := by
            by_contra h
            have hp : max p L = p := max_eq_left (le_of_not_ge h)
            rw [hp] at hya
            linarith
          exact hya.trans (max_le hpL le_rfl)
        · apply hfU y
          have hUq : U ≤ q := by
            by_contra h
            have hq : min q U = q := min_eq_left (le_of_not_ge h)
            rw [hq] at hyb
            linarith
          exact (le_min hUq le_rfl).trans hyb.le
      simp [Set.indicator_of_mem hn, Set.indicator_of_notMem hc, hf]
  · have hc : y ∉ Set.Ioc (max p L) (min q U) := by
      intro hc
      apply hn
      exact ⟨(le_max_left _ _).trans_lt hc.1, hc.2.trans (min_le_left _ _)⟩
    simp [Set.indicator_of_notMem hn, Set.indicator_of_notMem hc]

/-- The endpoint majorant is nonnegative at positive scale. -/
theorem endpointNearBound_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ (√(2 * t))⁻¹ *
      (2 * endpointSingularMass + 256 * (2 : ℝ) ^ (1 / 4 : ℝ)) := by
  have hm : 0 ≤ endpointSingularMass := by
    dsimp [endpointSingularMass]
    positivity
  positivity

/-- The full near-window integral has a uniform bound for every index in the
endpoint region, whether or not its window meets the arcsine support. -/
theorem integral_nearWindowLog_mul_density_le_endpoint_full {t i : ℝ} (ht : 0 < t)
    (hi3 : 2 * t - |i| < 3) :
    (∫ y in i - 2..i + 2, nearWindowLog i y * scaledArcsineDensity t y) ≤
      (√(2 * t))⁻¹ * (2 * endpointSingularMass + 256 * (2 : ℝ) ^ (1 / 4 : ℝ)) := by
  let f : ℝ → ℝ := fun y => nearWindowLog i y * scaledArcsineDensity t y
  have hL : ∀ y, y ≤ -2 * t → f y = 0 := by
    intro y hy
    have hy0 : y < 0 := by linarith
    have ha : 2 * t ≤ |y| := by rw [abs_of_neg hy0]; linarith
    simp [f, scaledArcsineDensity_eq_zero_of_nonpos ht (by linarith)]
  have hU : ∀ y, 2 * t ≤ y → f y = 0 := by
    intro y hy
    have hy0 : 0 ≤ y := by linarith
    have ha : 2 * t ≤ |y| := by rw [abs_of_nonneg hy0]; exact hy
    simp [f, scaledArcsineDensity_eq_zero_of_nonpos ht (by linarith)]
  by_cases hab : max (i - 2) (-2 * t) ≤ min (i + 2) (2 * t)
  · rw [intervalIntegral_eq_clipped_of_eq_zero (f := f) (by linarith) (by linarith) hab hL hU]
    exact integral_nearWindowLog_mul_density_le_endpoint_clipped ht rfl rfl hab hi3
  · have hd : i + 2 < -2 * t ∨ 2 * t < i - 2 := by
      by_contra h
      push_neg at h
      apply hab
      exact max_le (le_min (by linarith) h.2) (le_min h.1 (by linarith))
    have hz : ∀ y ∈ Set.uIcc (i - 2) (i + 2), f y = 0 := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith : i - 2 ≤ i + 2)] at hy
      rcases hd with h | h
      · exact hL y (hy.2.trans h.le)
      · exact hU y (h.le.trans hy.1)
    have hzero : (∫ y in i - 2..i + 2, f y) = 0 := by
      calc
        _ = ∫ y in i - 2..i + 2, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          exact hz
        _ = 0 := by simp
    change (∫ y in i - 2..i + 2, f y) ≤ _
    rw [hzero]
    exact endpointNearBound_nonneg ht

end LargestTypicalDegrees
