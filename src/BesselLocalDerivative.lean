/-
Unified local `t^(-3/4) * d_i^(1/4)` Bessel derivative estimate.
-/
import BesselAwayEdgeDerivative
import BesselNearEdgeDerivative

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

lemma besselDerivativeScale_eq_rpow {t d : ℝ} (ht : 0 < t) (hd : 0 < d) :
    Real.sqrt (Real.sqrt (d / t)) / Real.sqrt t = t ^ (-3 / 4 : ℝ) * d ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  rw [show d / t = d * t ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; field_simp [ht.ne']]
  rw [Real.mul_rpow hd.le (Real.rpow_nonneg ht.le _)]
  rw [Real.mul_rpow (Real.rpow_nonneg hd.le _)
    (Real.rpow_nonneg (Real.rpow_nonneg ht.le _) _)]
  rw [← Real.rpow_mul hd.le, ← Real.rpow_mul ht.le]
  rw [div_eq_mul_inv, ← Real.rpow_neg ht.le]
  rw [← Real.rpow_mul ht.le]
  rw [mul_assoc, ← Real.rpow_add ht]
  norm_num
  ring

lemma nearEdgeDerivativeConst_le_belowEdgeDerivativeConst :
    nearEdgeDerivativeConst ≤ belowEdgeDerivativeConst := by
  dsimp [nearEdgeDerivativeConst, belowEdgeDerivativeConst]
  have hs : 0 ≤ Real.sqrt (Real.pi / 2) := Real.sqrt_nonneg _
  linarith [Real.pi_pos]

/-- Unified local derivative estimate with `d = |i-2t|` and
`d_i = t^(1/3) + d`.  The remaining large-distance regime is excluded by the
explicit `d/t <= (pi/8)^2` hypothesis. -/
theorem norm_besselPrimeZ_two_mul_le_local_rpow (i : ℤ) {t d : ℝ}
    (ht : 27 ≤ t) (hi : |(i : ℝ) - 2 * t| = d)
    (hdπ : d / t ≤ (Real.pi / 8) ^ 2) :
    ‖besselPrimeZ i (2 * t)‖ ≤ belowEdgeDerivativeConst / Real.pi *
      (t ^ (-3 / 4 : ℝ) * (t ^ (1 / 3 : ℝ) + d) ^ (1 / 4 : ℝ)) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hd0 : 0 ≤ d := by rw [← hi]; exact abs_nonneg _
  have hD0 : 0 < t ^ (1 / 3 : ℝ) + d :=
    add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos ht0 _) hd0
  have hC : nearEdgeDerivativeConst / Real.pi ≤ belowEdgeDerivativeConst / Real.pi :=
    div_le_div_of_nonneg_right nearEdgeDerivativeConst_le_belowEdgeDerivativeConst Real.pi_pos.le
  by_cases hnear : d ≤ t ^ (1 / 3 : ℝ)
  · have hi' : |(i : ℝ) - 2 * t| ≤ t ^ (1 / 3 : ℝ) := by rw [hi]; exact hnear
    have hD : t ^ (1 / 3 : ℝ) ≤ t ^ (1 / 3 : ℝ) + d := by linarith
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ht0.le _) hD
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ht0.le (-3 / 4 : ℝ))
    have heq : t ^ (-3 / 4 : ℝ) * (t ^ (1 / 3 : ℝ)) ^ (1 / 4 : ℝ) =
        t ^ (-2 / 3 : ℝ) := by
      rw [← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
      norm_num
    rw [heq] at hmul
    calc
      ‖besselPrimeZ i (2 * t)‖ ≤ nearEdgeDerivativeConst / Real.pi * t ^ (-2 / 3 : ℝ) :=
        norm_besselPrimeZ_two_mul_le_near_edge_rpow i ht hi'
      _ ≤ belowEdgeDerivativeConst / Real.pi * t ^ (-2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg ht0.le _)
      _ ≤ belowEdgeDerivativeConst / Real.pi *
          (t ^ (-3 / 4 : ℝ) * (t ^ (1 / 3 : ℝ) + d) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul
          (div_nonneg belowEdgeDerivativeConst_pos.le Real.pi_pos.le)
  · have haway : t ^ (1 / 3 : ℝ) < d := lt_of_not_ge hnear
    have hd : 0 < d := (Real.rpow_pos_of_pos ht0 _).trans haway
    have hD : d ≤ t ^ (1 / 3 : ℝ) + d := by
      have := Real.rpow_nonneg ht0.le (1 / 3 : ℝ)
      linarith
    have hpow := Real.rpow_le_rpow hd.le hD (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg ht0.le (-3 / 4 : ℝ))
    calc
      ‖besselPrimeZ i (2 * t)‖ ≤ belowEdgeDerivativeConst / Real.pi *
          (Real.sqrt (Real.sqrt (d / t)) / Real.sqrt t) :=
        norm_besselPrimeZ_two_mul_le_away_edge_of_dist i ht1 hi hd hdπ haway
      _ = belowEdgeDerivativeConst / Real.pi * (t ^ (-3 / 4 : ℝ) * d ^ (1 / 4 : ℝ)) := by
        rw [besselDerivativeScale_eq_rpow ht0 hd]
      _ ≤ belowEdgeDerivativeConst / Real.pi *
          (t ^ (-3 / 4 : ℝ) * (t ^ (1 / 3 : ℝ) + d) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hmul
          (div_nonneg belowEdgeDerivativeConst_pos.le Real.pi_pos.le)

end LargestTypicalDegrees
