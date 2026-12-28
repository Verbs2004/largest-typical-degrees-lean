/-
Uniform all-order Bessel derivative estimate.

The accepted local estimate is combined with a large-distance estimate
obtained from `2 J_i' = J_{i-1} - J_{i+1}` and the uniform unweighted bound.
-/
import BesselDerivativeRecurrence
import BesselDerivativeSymmetry
import BesselUniform
import BesselLocalDerivative

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Augmented distance to the nearer of the two Bessel edges. -/
noncomputable def besselEdgeScale (i : ℤ) (t : ℝ) : ℝ :=
  t ^ (1 / 3 : ℝ) + |(|(i : ℝ)| - 2 * t)|

lemma besselEdgeScale_pos (i : ℤ) {t : ℝ} (ht : 0 < t) :
    0 < besselEdgeScale i t := by
  unfold besselEdgeScale
  exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos ht _) (abs_nonneg _)

lemma abs_besselEdgeScale_sub_le (i j : ℤ) (t : ℝ) :
    |besselEdgeScale j t - besselEdgeScale i t| ≤ |(j : ℝ) - (i : ℝ)| := by
  unfold besselEdgeScale
  rw [show t ^ (1 / 3 : ℝ) + |(|(j : ℝ)| - 2 * t)| -
    (t ^ (1 / 3 : ℝ) + |(|(i : ℝ)| - 2 * t)|) =
    |(|(j : ℝ)| - 2 * t)| - |(|(i : ℝ)| - 2 * t)| by ring]
  calc
    |(|(|(j : ℝ)| - 2 * t)| - |(|(i : ℝ)| - 2 * t)|)| ≤
        |((|(j : ℝ)| - 2 * t) - (|(i : ℝ)| - 2 * t))| :=
      abs_abs_sub_abs_le_abs_sub _ _
    _ = |(|(j : ℝ)| - |(i : ℝ)|)| := by congr 1; ring
    _ ≤ |(j : ℝ) - (i : ℝ)| := abs_abs_sub_abs_le_abs_sub _ _

lemma besselEdgeScale_le_two_of_near {i j : ℤ} {t s : ℝ}
    (hs : besselEdgeScale i t = s) (hs3 : 3 ≤ s)
    (hij : |(j : ℝ) - (i : ℝ)| ≤ 1) :
    s ≤ 2 * besselEdgeScale j t := by
  have h := (abs_besselEdgeScale_sub_le i j t).trans hij
  rw [hs] at h
  have h' := neg_le_of_abs_le h
  nlinarith

lemma div_sqrt_sqrt_right_le_two {C x y : ℝ}
    (hC : 0 ≤ C) (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ 2 * y) :
    C / Real.sqrt (Real.sqrt y) ≤
      (2 * C) / Real.sqrt (Real.sqrt x) := by
  have hq := sqrt_sqrt_le_two_sqrt_sqrt_of_le_two hy.le hx.le hxy
  have hxq : 0 < Real.sqrt (Real.sqrt x) := by positivity
  have hyq : 0 < Real.sqrt (Real.sqrt y) := by positivity
  calc
    C / Real.sqrt (Real.sqrt y) = (2 * C) / (2 * Real.sqrt (Real.sqrt y)) := by
      field_simp [hyq.ne']
    _ ≤ (2 * C) / Real.sqrt (Real.sqrt x) :=
      div_le_div_of_nonneg_left (by positivity) hxq hq

lemma fourthRoot_mul_derivativeScale {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Real.sqrt (Real.sqrt (t * s)) *
      (t ^ (-3 / 4 : ℝ) * s ^ (1 / 4 : ℝ)) = Real.sqrt (s / t) := by
  rw [← besselDerivativeScale_eq_rpow ht hs]
  have hinner : Real.sqrt (t * s) * Real.sqrt (s / t) = s := by
    rw [← Real.sqrt_mul (mul_nonneg ht.le hs.le)]
    rw [show (t * s) * (s / t) = s ^ 2 by field_simp [ht.ne']]
    exact Real.sqrt_sq hs.le
  have hprod : Real.sqrt (Real.sqrt (t * s)) * Real.sqrt (Real.sqrt (s / t)) =
      Real.sqrt s := by
    rw [← Real.sqrt_mul (Real.sqrt_nonneg _), hinner]
  calc
    Real.sqrt (Real.sqrt (t * s)) *
        (Real.sqrt (Real.sqrt (s / t)) / Real.sqrt t) =
      (Real.sqrt (Real.sqrt (t * s)) * Real.sqrt (Real.sqrt (s / t))) /
        Real.sqrt t := by ring
    _ = Real.sqrt s / Real.sqrt t := by rw [hprod]
    _ = Real.sqrt (s / t) := (Real.sqrt_div hs.le t).symm

lemma inv_fourthRoot_le_derivativeScale {t s c : ℝ}
    (ht : 0 < t) (hs : 0 < s) (hc : 0 < c) (hcs : c ≤ s / t) :
    1 / Real.sqrt (Real.sqrt (t * s)) ≤
      (1 / Real.sqrt c) * (t ^ (-3 / 4 : ℝ) * s ^ (1 / 4 : ℝ)) := by
  have hq : 0 < Real.sqrt (Real.sqrt (t * s)) := by positivity
  have hid := fourthRoot_mul_derivativeScale ht hs
  rw [div_le_iff₀ hq]
  calc
    (1 : ℝ) = (1 / Real.sqrt c) * Real.sqrt c := by
      field_simp [(Real.sqrt_pos.mpr hc).ne']
    _ ≤ (1 / Real.sqrt c) * (Real.sqrt (Real.sqrt (t * s)) *
        (t ^ (-3 / 4 : ℝ) * s ^ (1 / 4 : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hid]
      exact Real.sqrt_le_sqrt hcs
    _ = ((1 / Real.sqrt c) * (t ^ (-3 / 4 : ℝ) * s ^ (1 / 4 : ℝ))) *
        Real.sqrt (Real.sqrt (t * s)) := by ring

/-- Constant supplied by the large-distance recurrence argument. -/
noncomputable def besselDerivativeLargeConst : ℝ :=
  16 * besselUniformConst / Real.pi

/-- Large-distance derivative estimate, written on the exact paper scale. -/
theorem norm_besselPrimeZ_two_mul_le_large_rpow (i : ℤ) {t : ℝ}
    (ht : 27 ≤ t)
    (hfar : (Real.pi / 8) ^ 2 < |(|(i : ℝ)| - 2 * t)| / t) :
    ‖besselPrimeZ i (2 * t)‖ ≤ besselDerivativeLargeConst *
      (t ^ (-3 / 4 : ℝ) * (besselEdgeScale i t) ^ (1 / 4 : ℝ)) := by
  have ht0 : 0 < t := by linarith
  let s : ℝ := besselEdgeScale i t
  have hs : 0 < s := besselEdgeScale_pos i ht0
  have hu : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
  have hu3pow : (t ^ (1 / 3 : ℝ)) ^ 3 = t := cube_root_rpow_cube ht0
  have hu3 : 3 ≤ t ^ (1 / 3 : ℝ) := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h hu.le (by norm_num : 3 ≠ 0)
    rw [hu3pow] at hp
    norm_num at hp
    linarith
  have hs3 : 3 ≤ s := by
    dsimp [s, besselEdgeScale]
    have hD := abs_nonneg (|(i : ℝ)| - 2 * t)
    linarith
  have hcs : (Real.pi / 8) ^ 2 ≤ s / t := by
    apply hfar.le.trans
    unfold s besselEdgeScale
    have h := Real.rpow_nonneg ht0.le (1 / 3 : ℝ)
    have hD := abs_nonneg (|(i : ℝ)| - 2 * t)
    gcongr
    linarith
  have hscale := inv_fourthRoot_le_derivativeScale ht0 hs
    (sq_pos_of_pos (by positivity : 0 < Real.pi / 8)) hcs
  have hcsqrt : Real.sqrt ((Real.pi / 8) ^ 2) = Real.pi / 8 :=
    Real.sqrt_sq (by positivity)
  have hpredScale : s ≤ 2 * besselEdgeScale (i - 1) t := by
    apply besselEdgeScale_le_two_of_near (j := i - 1) rfl hs3
    push_cast
    norm_num
  have hsuccScale : s ≤ 2 * besselEdgeScale (i + 1) t := by
    apply besselEdgeScale_le_two_of_near (j := i + 1) rfl hs3
    push_cast
    norm_num
  have hpred : besselUniformConst /
        Real.sqrt (Real.sqrt (t * besselEdgeScale (i - 1) t)) ≤
      (2 * besselUniformConst) / Real.sqrt (Real.sqrt (t * s)) := by
    apply div_sqrt_sqrt_right_le_two besselUniformConst_pos.le
      (mul_pos ht0 hs) (mul_pos ht0 (besselEdgeScale_pos (i - 1) ht0))
    have h := mul_le_mul_of_nonneg_left hpredScale ht0.le
    nlinarith
  have hsucc : besselUniformConst /
        Real.sqrt (Real.sqrt (t * besselEdgeScale (i + 1) t)) ≤
      (2 * besselUniformConst) / Real.sqrt (Real.sqrt (t * s)) := by
    apply div_sqrt_sqrt_right_le_two besselUniformConst_pos.le
      (mul_pos ht0 hs) (mul_pos ht0 (besselEdgeScale_pos (i + 1) ht0))
    have h := mul_le_mul_of_nonneg_left hsuccScale ht0.le
    nlinarith
  have hpredJ := norm_besselJZ_two_mul_le_uniform (i - 1) (by linarith : 1 ≤ t)
  have hsuccJ := norm_besselJZ_two_mul_le_uniform (i + 1) (by linarith : 1 ≤ t)
  change ‖besselJZ (i - 1) (2 * t)‖ ≤ besselUniformConst /
    Real.sqrt (Real.sqrt (t * besselEdgeScale (i - 1) t)) at hpredJ
  change ‖besselJZ (i + 1) (2 * t)‖ ≤ besselUniformConst /
    Real.sqrt (Real.sqrt (t * besselEdgeScale (i + 1) t)) at hsuccJ
  have hrec : ‖besselPrimeZ i (2 * t)‖ ≤
      (2 * besselUniformConst) / Real.sqrt (Real.sqrt (t * s)) := by
    rw [besselPrimeZ_eq_pred_sub_succ]
    calc
      ‖(besselJZ (i - 1) (2 * t) - besselJZ (i + 1) (2 * t)) / 2‖ ≤
          (‖besselJZ (i - 1) (2 * t)‖ + ‖besselJZ (i + 1) (2 * t)‖) / 2 := by
        have h := norm_sub_le (besselJZ (i - 1) (2 * t)) (besselJZ (i + 1) (2 * t))
        rw [norm_div]
        norm_num [Real.norm_eq_abs] at h ⊢
        exact div_le_div_of_nonneg_right h (by norm_num)
      _ ≤ (besselUniformConst / Real.sqrt (Real.sqrt (t * besselEdgeScale (i - 1) t)) +
          besselUniformConst / Real.sqrt (Real.sqrt (t * besselEdgeScale (i + 1) t))) / 2 := by
        gcongr
      _ ≤ ((2 * besselUniformConst) / Real.sqrt (Real.sqrt (t * s)) +
          (2 * besselUniformConst) / Real.sqrt (Real.sqrt (t * s))) / 2 := by
        gcongr
      _ = (2 * besselUniformConst) / Real.sqrt (Real.sqrt (t * s)) := by ring
  change ‖besselPrimeZ i (2 * t)‖ ≤ besselDerivativeLargeConst *
    (t ^ (-3 / 4 : ℝ) * s ^ (1 / 4 : ℝ))
  apply hrec.trans
  calc
    (2 * besselUniformConst) / Real.sqrt (Real.sqrt (t * s)) =
        (2 * besselUniformConst) * (1 / Real.sqrt (Real.sqrt (t * s))) := by ring
    _ ≤ (2 * besselUniformConst) *
        ((1 / Real.sqrt ((Real.pi / 8) ^ 2)) *
          (t ^ (-3 / 4 : ℝ) * s ^ (1 / 4 : ℝ))) := by
      exact mul_le_mul_of_nonneg_left hscale
        (mul_nonneg (by norm_num) besselUniformConst_pos.le)
    _ = besselDerivativeLargeConst * (t ^ (-3 / 4 : ℝ) * s ^ (1 / 4 : ℝ)) := by
      rw [hcsqrt]
      unfold besselDerivativeLargeConst
      field_simp [Real.pi_ne_zero]
      <;> ring

/-- Uniform constant for the local and large-distance derivative regimes. -/
noncomputable def besselDerivativeUniformConst : ℝ :=
  max (belowEdgeDerivativeConst / Real.pi) besselDerivativeLargeConst

lemma besselDerivativeUniformConst_pos : 0 < besselDerivativeUniformConst := by
  have h := div_pos belowEdgeDerivativeConst_pos Real.pi_pos
  exact h.trans_le (le_max_left _ _)

/-- **Uniform weighted Bessel crossing estimate.**  For every integer order,
including both edges and the large-distance regime, the actual derivative is
bounded by an absolute constant times `t^(-3/4) * d_i^(1/4)`. -/
theorem norm_besselPrimeZ_two_mul_le_uniform_rpow (i : ℤ) {t : ℝ}
    (ht : 27 ≤ t) :
    ‖besselPrimeZ i (2 * t)‖ ≤ besselDerivativeUniformConst *
      (t ^ (-3 / 4 : ℝ) * (besselEdgeScale i t) ^ (1 / 4 : ℝ)) := by
  have ht0 : 0 < t := by linarith
  have hR : 0 ≤ t ^ (-3 / 4 : ℝ) * (besselEdgeScale i t) ^ (1 / 4 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg ht0.le _)
      (Real.rpow_nonneg (besselEdgeScale_pos i ht0).le _)
  by_cases hlocal : |(|(i : ℝ)| - 2 * t)| / t ≤ (Real.pi / 8) ^ 2
  · by_cases hi0 : 0 ≤ (i : ℝ)
    · have hdπ : |(i : ℝ) - 2 * t| / t ≤ (Real.pi / 8) ^ 2 := by
        simpa only [abs_of_nonneg hi0] using hlocal
      have h := norm_besselPrimeZ_two_mul_le_local_rpow i ht rfl hdπ
      have hS : ‖besselPrimeZ i (2 * t)‖ ≤ belowEdgeDerivativeConst / Real.pi *
          (t ^ (-3 / 4 : ℝ) * (besselEdgeScale i t) ^ (1 / 4 : ℝ)) := by
        simpa only [besselEdgeScale, abs_of_nonneg hi0] using h
      exact hS.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR)
    · rw [← norm_besselPrimeZ_neg i (2 * t)]
      have hdπ : |((-i : ℤ) : ℝ) - 2 * t| / t ≤ (Real.pi / 8) ^ 2 := by
        push_cast
        simpa only [abs_of_neg (lt_of_not_ge hi0)] using hlocal
      have h := norm_besselPrimeZ_two_mul_le_local_rpow (-i) ht rfl hdπ
      push_cast at h
      have hS : ‖besselPrimeZ (-i) (2 * t)‖ ≤ belowEdgeDerivativeConst / Real.pi *
          (t ^ (-3 / 4 : ℝ) * (besselEdgeScale i t) ^ (1 / 4 : ℝ)) := by
        simpa only [besselEdgeScale, abs_of_neg (lt_of_not_ge hi0)] using h
      exact hS.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR)
  · have h := norm_besselPrimeZ_two_mul_le_large_rpow i ht (lt_of_not_ge hlocal)
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)

end LargestTypicalDegrees
