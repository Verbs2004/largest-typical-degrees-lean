import GlobalSupportChoice
import MaximalKroneckerAsymptotics

/-!
# Paper-error form of the low-information global bound

All logarithms are compared with `log n`, and `sqrt n ^ (2/3)` is identified
with `n ^ (1/3)`.  This yields the exact `paperMaxDegreeError` scale.
-/

noncomputable section

set_option maxHeartbeats 800000

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Final explicit constant in the low-information estimate. -/
noncomputable def actualGlobalErrorConstant (Cinfo : ℝ) : ℝ :=
  239 + 2 * actualPairingConstant Cinfo + 5 * actualHeightConstant Cinfo

/-- `log n ≥ 1` for `n ≥ 4`. -/
theorem one_le_log_nat_of_four_le {n : ℕ} (hn : 4 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have H := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at H
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by norm_num at H; linarith
  have hlog4 : 1 ≤ Real.log (4 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith
  exact hlog4.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

/-- The global scale power is exactly the paper's power. -/
theorem arcsineScale_two_thirds (n : ℕ) :
    arcsineScale n ^ ((2 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) / 3) := by
  unfold arcsineScale
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

/-- **Uniform low-information estimate with `paperMaxDegreeError`.** -/
theorem eventual_lowInformation_global_bound (C0 Cinfo : ℝ) (hCinfo : 0 < Cinfo) :
    ∀ᶠ n : ℕ in atTop, ∀ μ : YoungDiagramOf n,
      tableauInformation μ.1 ≤ Cinfo * arcsineScale n →
      (μ.1.rowLen 0 : ℝ) < C0 * arcsineScale n →
      (μ.1.colLen 0 : ℝ) < C0 * arcsineScale n →
      2 * maximalDegreeConstant * arcsineScale n -
        actualGlobalErrorConstant Cinfo * paperMaxDegreeError n ≤ tableauInformation μ.1 := by
  filter_upwards [eventually_globalSupportAdmissible C0, eventually_ge_atTop 4] with n hs hn
  intro μ hinfo hrow hcol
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
  have hcard : 0 < μ.1.card := by rw [μ.2]; exact hn0
  have ht : 1 ≤ t := by
    have H := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1)
    simpa [t, arcsineScale] using H
  have ht0 : 0 < t := by linarith
  have hrowN : μ.1.rowLen 0 ≤ N := side_le_globalSupportRadius_of_lt hrow
  have hcolN : μ.1.colLen 0 ≤ N := side_le_globalSupportRadius_of_lt hcol
  have hNc : N ≤ μ.1.card := by rw [μ.2]; exact hs.card_le
  have ht' : 1 ≤ arcsineScale μ.1.card := by rwa [μ.2]
  have hJN' : maximalDegreeCutoff (arcsineScale μ.1.card) ≤ N := by
    rw [μ.2]
    exact hs.cutoff_le
  have hRad' : (arcsineRoundedLaw (arcsineScale μ.1.card)).radius ≤ N := by
    rw [μ.2]
    exact hs.arcsine_le
  have hinfo' : tableauInformation μ.1 ≤ Cinfo * arcsineScale μ.1.card := by rwa [μ.2]
  have hLt' : 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ)) ≤
      arcsineScale μ.1.card := by
    rw [μ.2]
    exact hs.log_le_scale
  have hH := actual_tableauInformation_lower_cutoff μ.1 hCinfo hcard ht' hs.one_le hJN'
    hrowN hcolN hRad' hNc hinfo' hLt'
  rw [μ.2] at hH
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
  change 2 * maximalDegreeConstant * t - 10 * V - Cp * (1 + Real.log (N : ℝ)) * V -
    (209 + 9 * Real.log (2 * t)) -
    (Real.log (n : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
      1 / (12 * (n : ℝ))) - Real.log 2 - Ch * √L * √t ≤ tableauInformation μ.1 at hH
  change 2 * maximalDegreeConstant * t - actualGlobalErrorConstant Cinfo * P ≤ tableauInformation μ.1
  unfold actualGlobalErrorConstant
  dsimp only [Cp, Ch] at hpair hheight ⊢
  nlinarith [hH, hcut, hpair, href, hheight]

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- The final low-information error constant is nonnegative. -/
theorem actualGlobalErrorConstant_nonneg (Cinfo : ℝ) :
    0 ≤ actualGlobalErrorConstant Cinfo := by
  unfold actualGlobalErrorConstant actualPairingConstant actualHeightConstant
  have hF := uniformFirstVariationBound_nonneg
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  positivity

end LargestTypicalDegrees
