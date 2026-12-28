import GlobalNearResidual
import GlobalLowInformation

/-!
# Numerical bound for the total cutoff error

This diagram-independent estimate is shared by the global maximum and the
near-maximizer residual analysis.
-/

noncomputable section

set_option maxHeartbeats 800000

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The total cutoff error is dominated by the global paper-error constant. -/
theorem eventual_actualCutoffErrorTerms_le (C0 Cinfo : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      actualCutoffErrorTerms Cinfo n (globalSupportRadius C0 n) ≤
        actualGlobalErrorConstant Cinfo * paperMaxDegreeError n := by
  filter_upwards [eventually_globalSupportAdmissible C0, eventually_ge_atTop 4] with n hs hn
  let t := arcsineScale n
  let N := globalSupportRadius C0 n
  let L := 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))
  let V := t ^ ((2 : ℝ) / 3)
  let Cp := actualPairingConstant Cinfo
  let Ch := actualHeightConstant Cinfo
  let P := paperMaxDegreeError n
  have hn0 : 0 < n := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR0 : 0 ≤ (n : ℝ) := by positivity
  have ht : 1 ≤ t := by
    have H := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1)
    simpa [t, arcsineScale] using H
  have ht0 : 0 < t := by linarith
  have hVn : V = (n : ℝ) ^ ((1 : ℝ) / 3) := arcsineScale_two_thirds n
  have hpaper : P = V * Real.log (n : ℝ) := by
    dsimp [P, V]
    rw [paperMaxDegreeError, arcsineScale_two_thirds n]
  have hlogn1 : 1 ≤ Real.log (n : ℝ) := one_le_log_nat_of_four_le hn
  have hlogn0 : 0 ≤ Real.log (n : ℝ) := by linarith
  have hV1 : 1 ≤ V := Real.one_le_rpow ht (by norm_num)
  have hV0 : 0 ≤ V := Real.rpow_nonneg ht0.le _
  have hP0 : 0 ≤ P := by rw [hpaper]; positivity
  have hN1 : 1 ≤ N := hs.one_le
  have hlogN : Real.log (N : ℝ) ≤ Real.log (n : ℝ) := by
    apply Real.log_le_log (by exact_mod_cast (show 0 < N by omega))
    exact_mod_cast hs.card_le
  have hlogN2 : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
  have hCp0 : 0 ≤ Cp := by dsimp [Cp, actualPairingConstant]; positivity
  have hCh0 : 0 ≤ Ch := by
    dsimp [Ch, actualHeightConstant]
    have := uniformFirstVariationBound_nonneg
    have : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    positivity
  have hcut : 10 * V ≤ 10 * P := by
    rw [hpaper]
    nlinarith [mul_le_mul_of_nonneg_left hlogn1 hV0]
  have hpair : Cp * (1 + Real.log (N : ℝ)) * V ≤ 2 * Cp * P := by
    have hcoef : 0 ≤ Cp * V := mul_nonneg hCp0 hV0
    have hmul := mul_le_mul_of_nonneg_left hlogN2 hcoef
    calc
      _ = (Cp * V) * (1 + Real.log (N : ℝ)) := by ring
      _ ≤ (Cp * V) * (2 * Real.log (n : ℝ)) := hmul
      _ = 2 * Cp * P := by rw [hpaper]; ring
  have hL1 : 1 ≤ L := by
    dsimp [L]
    have hn' : (1 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * N + 1 by omega)
    have harg : 1 ≤ Real.pi * ((2 * N + 1 : ℕ) : ℝ) := by
      nlinarith [Real.pi_gt_three]
    have := Real.log_nonneg harg
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hL25 : L ≤ 25 * Real.log (n : ℝ) := by
    have H := hs.log_le_linear
    change L ≤ 1 + 24 * Real.log (n : ℝ) at H
    nlinarith
  have hLsqrt : √L ≤ 5 * √(Real.log (n : ℝ)) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt hL0, mul_pow, Real.sq_sqrt hlogn0]
    norm_num
    exact hL25
  have hV2 : V ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hVn, ← Real.rpow_natCast, ← Real.rpow_mul hnR0]
    norm_num
  have htV2 : t ≤ V ^ 2 := by
    rw [hV2]
    dsimp [t, arcsineScale]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hsqrtTP : √(t * Real.log (n : ℝ)) ≤ P := by
    rw [hpaper]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt (mul_nonneg ht0.le hlogn0), mul_pow]
    calc
      t * Real.log (n : ℝ) ≤ V ^ 2 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right htV2 hlogn0
      _ ≤ V ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
  have hZ : √L * √t ≤ 5 * P := by
    calc
      _ ≤ (5 * √(Real.log (n : ℝ))) * √t :=
        mul_le_mul_of_nonneg_right hLsqrt (Real.sqrt_nonneg _)
      _ = 5 * √(t * Real.log (n : ℝ)) := by
        rw [Real.sqrt_mul ht0.le]
        ring
      _ ≤ 5 * P := mul_le_mul_of_nonneg_left hsqrtTP (by norm_num)
  have hheight : Ch * √L * √t ≤ 5 * Ch * P := by
    have hmul := mul_le_mul_of_nonneg_left hZ hCh0
    nlinarith
  have hlog2t : Real.log (2 * t) = Real.log 2 + Real.log t := by
    rw [Real.log_mul (by norm_num) (ne_of_gt ht0)]
  have hlogn : Real.log (n : ℝ) = 2 * Real.log t := by
    dsimp [t, arcsineScale]
    rw [Real.log_sqrt hnR0]
    ring
  have hlog2pi : Real.log (2 * Real.pi) ≤ 8 :=
    (le_abs_self _).trans abs_log_two_pi_le_eight
  have hlog2 : Real.log 2 ≤ 1 := by
    have H := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    linarith
  have hinv : 1 / (12 * (n : ℝ)) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    nlinarith
  have hrefSmall : (209 + 9 * Real.log (2 * t)) +
      (Real.log (n : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
        1 / (12 * (n : ℝ))) + Real.log 2 ≤ 224 + 5 * Real.log (n : ℝ) := by
    nlinarith
  have href : (209 + 9 * Real.log (2 * t)) +
      (Real.log (n : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
        1 / (12 * (n : ℝ))) + Real.log 2 ≤ 229 * P := by
    have h1 : 224 + 5 * Real.log (n : ℝ) ≤ 229 * Real.log (n : ℝ) := by nlinarith
    have h2 : 229 * Real.log (n : ℝ) ≤ 229 * P := by
      rw [hpaper]
      nlinarith [mul_le_mul_of_nonneg_left hV1 hlogn0]
    exact hrefSmall.trans (h1.trans h2)
  unfold actualCutoffErrorTerms actualGlobalErrorConstant
  change 10 * V + Cp * (1 + Real.log (N : ℝ)) * V +
    (209 + 9 * Real.log (2 * t)) +
    (Real.log (n : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
      1 / (12 * (n : ℝ))) + Real.log 2 + Ch * √L * √t ≤
    (239 + 2 * Cp + 5 * Ch) * P
  nlinarith [hcut, hpair, href, hheight]

end LargestTypicalDegrees
