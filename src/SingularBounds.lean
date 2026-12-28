/- Explicit integrable majorants for logarithmic inverse-square-root singularities. -/
import Mathlib

open scoped BigOperators Topology Real
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- A deliberately nonoptimized logarithm bound on `(0,5]`. -/
theorem abs_log_le_thirtyTwo_rpow_neg_quarter {x : ℝ} (hx : 0 < x) (hx5 : x ≤ 5) :
    |Real.log x| ≤ 32 * x ^ (-(1 / 4) : ℝ) := by
  by_cases hx1 : x ≤ 1
  · have hlog := Real.log_le_sub_one_of_pos
      (Real.rpow_pos_of_pos hx (-(1 / 4) : ℝ))
    rw [Real.log_rpow hx] at hlog
    rw [abs_of_nonpos (Real.log_nonpos hx.le hx1)]
    nlinarith [Real.rpow_nonneg hx.le (-(1 / 4) : ℝ)]
  · have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hquarter : x ^ (1 / 4 : ℝ) ≤ x := by
      calc
        x ^ (1 / 4 : ℝ) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num)
        _ = x := Real.rpow_one x
    have hinv : x⁻¹ ≤ (x ^ (1 / 4 : ℝ))⁻¹ :=
      (inv_le_inv₀ hx (Real.rpow_pos_of_pos hx (1 / 4 : ℝ))).2 hquarter
    have h15 : 1 / 5 ≤ x⁻¹ := by
      rw [show (1 / 5 : ℝ) = 5⁻¹ by norm_num]
      exact (inv_le_inv₀ (by norm_num) hx).2 hx5
    have hrpow : 1 / 5 ≤ x ^ (-(1 / 4) : ℝ) := by
      rw [Real.rpow_neg hx.le]
      exact h15.trans hinv
    rw [abs_of_nonneg (Real.log_nonneg hx1')]
    have hlog := Real.log_le_sub_one_of_pos hx
    nlinarith

/-- The resulting integrable `x^(-3/4)` majorant. -/
theorem abs_log_div_sqrt_le_thirtyTwo_rpow {x : ℝ} (hx : 0 < x) (hx5 : x ≤ 5) :
    |Real.log x| / √x ≤ 32 * x ^ (-(3 / 4) : ℝ) := by
  calc
    |Real.log x| / √x = |Real.log x| * x ^ (-(1 / 2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hx.le, div_eq_mul_inv]
    _ ≤ (32 * x ^ (-(1 / 4) : ℝ)) * x ^ (-(1 / 2) : ℝ) :=
      mul_le_mul_of_nonneg_right (abs_log_le_thirtyTwo_rpow_neg_quarter hx hx5)
        (Real.rpow_nonneg hx.le _)
    _ = 32 * x ^ (-(3 / 4) : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hx]
      congr 2
      ring

theorem intervalIntegrable_abs_log_div_sqrt {B : ℝ} (hB : 0 ≤ B) (hB5 : B ≤ 5) :
    IntervalIntegrable (fun x => |Real.log x| / √x) volume 0 B := by
  have hmaj : IntervalIntegrable (fun x => 32 * x ^ (-(3 / 4) : ℝ)) volume 0 B :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(3 / 4))).const_mul 32
  apply hmaj.mono_fun
  · have hcont : ContinuousOn (fun x => |Real.log x| / √x) (Set.Ioc 0 B) := by
      intro x hx
      exact ((Real.continuousAt_log hx.1.ne').abs.div
        Real.continuous_sqrt.continuousAt (Real.sqrt_ne_zero'.2 hx.1)).continuousWithinAt
    simpa only [Set.uIoc_of_le hB] using hcont.aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_ae_restrict measurableSet_uIoc] with x hx
    have hx' : x ∈ Set.Ioc 0 B := by simpa only [Set.uIoc_of_le hB] using hx
    have hnonneg : 0 ≤ |Real.log x| / √x := by positivity
    have hmajnonneg : 0 ≤ 32 * x ^ (-(3 / 4) : ℝ) := by
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg hx'.1.le _)
    simp only [Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_of_nonneg hmajnonneg]
    exact abs_log_div_sqrt_le_thirtyTwo_rpow hx'.1 (hx'.2.trans hB5)

/-- An explicit finite integral bound, uniform on every bounded interval `(0,5]`. -/
theorem integral_abs_log_div_sqrt_le {B : ℝ} (hB : 0 ≤ B) (hB5 : B ≤ 5) :
    (∫ x in 0..B, |Real.log x| / √x) ≤ 128 * B ^ (1 / 4 : ℝ) := by
  have hf := intervalIntegrable_abs_log_div_sqrt hB hB5
  have hg : IntervalIntegrable (fun x => 32 * x ^ (-(3 / 4) : ℝ)) volume 0 B :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(3 / 4))).const_mul 32
  calc
    _ ≤ ∫ x in 0..B, 32 * x ^ (-(3 / 4) : ℝ) := by
      apply intervalIntegral.integral_mono_on hB hf hg
      intro x hx
      by_cases hx0 : x = 0
      · subst x
        simp [Real.zero_rpow]
      · exact abs_log_div_sqrt_le_thirtyTwo_rpow (lt_of_le_of_ne hx.1 (Ne.symm hx0))
          (hx.2.trans hB5)
    _ = 128 * B ^ (1 / 4 : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow
        (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4)))]
      norm_num [Real.zero_rpow]
      ring


/-- The unit logarithmic singularity has mass one. -/
theorem integral_abs_log_zero_one : (∫ x in 0..1, |Real.log x|) = 1 := by
  calc
    _ = ∫ x in 0..1, -Real.log x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      exact abs_of_nonpos (Real.log_nonpos hx.1 hx.2)
    _ = -(∫ x in 0..1, Real.log x) := intervalIntegral.integral_neg
    _ = 1 := by rw [integral_log]; norm_num

/-- The positive logarithm integral on `[1,2]`. -/
theorem integral_abs_log_one_two : (∫ x in 1..2, |Real.log x|) = 2 * Real.log 2 - 1 := by
  calc
    _ = ∫ x in 1..2, Real.log x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
      exact abs_of_nonneg (Real.log_nonneg hx.1)
    _ = 2 * Real.log 2 - 1 := by rw [integral_log]; norm_num; ring

/-- The exact local logarithmic mass on `(0,2)`. -/
theorem integral_abs_log_zero_two : (∫ x in 0..2, |Real.log x|) = 2 * Real.log 2 := by
  have h01 : IntervalIntegrable (fun x => |Real.log x|) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.abs
  have h12 : IntervalIntegrable (fun x => |Real.log x|) volume 1 2 :=
    intervalIntegral.intervalIntegrable_log'.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals h01 h12,
    integral_abs_log_zero_one, integral_abs_log_one_two]
  ring

/-- The exact symmetric logarithmic mass `∫₋₂² |log|s|| ds`. -/
theorem integral_abs_log_abs_neg_two_two :
    (∫ x in -2..2, |Real.log (|x|)|) = 4 * Real.log 2 := by
  have hleft : IntervalIntegrable (fun x => |Real.log x|) volume (-2) 0 :=
    intervalIntegral.intervalIntegrable_log'.abs
  have hright : IntervalIntegrable (fun x => |Real.log x|) volume 0 2 :=
    intervalIntegral.intervalIntegrable_log'.abs
  have hneg : (∫ x in -2..0, |Real.log x|) = ∫ x in 0..2, |Real.log x| := by
    calc
      _ = ∫ x in -2..0, |Real.log (-x)| := by
        apply intervalIntegral.integral_congr
        intro x hx
        change |Real.log x| = |Real.log (-x)|
        rw [Real.log_neg_eq_log]
      _ = _ := by
        simpa using (intervalIntegral.integral_comp_neg
          (a := -2) (b := 0) (fun x => |Real.log x|))
  simp only [Real.log_abs]
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright,
    hneg, integral_abs_log_zero_two]
  ring


/-- A two-scale bound for an endpoint singularity `u` and a logarithmic
singularity `r`.  The second term is used when `r < u`; the first when `u ≤ r`. -/
theorem abs_log_div_sqrt_le_two_scale {u r : ℝ} (hu : 0 < u) (hr : 0 < r)
    (hr2 : r ≤ 2) :
    |Real.log r| / √u ≤
      (2 * |Real.log u| + Real.log 2) / √u + |Real.log r| / √r := by
  have hsu : 0 < √u := Real.sqrt_pos.2 hu
  have hsr : 0 < √r := Real.sqrt_pos.2 hr
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  by_cases hur : u ≤ r
  · have hquot : 1 ≤ r / u := (le_div_iff₀ hu).2 (by nlinarith)
    have hlogquot : 0 ≤ Real.log (r / u) := Real.log_nonneg hquot
    have hfactor : r = u * (r / u) := by field_simp [hu.ne']
    have hlogr : Real.log r = Real.log u + Real.log (r / u) := by
      calc
        Real.log r = Real.log (u * (r / u)) := congrArg Real.log hfactor
        _ = _ := Real.log_mul hu.ne' (div_ne_zero hr.ne' hu.ne')
    have hquot2 : Real.log (r / u) ≤ Real.log 2 - Real.log u := by
      rw [← Real.log_div (by norm_num) hu.ne']
      exact Real.log_le_log (div_pos hr hu) (div_le_div_of_nonneg_right hr2 hu.le)
    have habs : |Real.log r| ≤ 2 * |Real.log u| + Real.log 2 := by
      rw [hlogr]
      calc
        |Real.log u + Real.log (r / u)| ≤ |Real.log u| + |Real.log (r / u)| :=
          abs_add_le _ _
        _ = |Real.log u| + Real.log (r / u) := by rw [abs_of_nonneg hlogquot]
        _ ≤ |Real.log u| + (Real.log 2 - Real.log u) := by linarith
        _ ≤ 2 * |Real.log u| + Real.log 2 := by
          have hleft := neg_abs_le (Real.log u)
          have hright := le_abs_self (Real.log u)
          linarith
    have hdiv : |Real.log r| / √u ≤ (2 * |Real.log u| + Real.log 2) / √u :=
      div_le_div_of_nonneg_right habs hsu.le
    exact hdiv.trans (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hsr.le))
  · have hru : r < u := lt_of_not_ge hur
    have hinv : (√u)⁻¹ ≤ (√r)⁻¹ :=
      (inv_le_inv₀ hsu hsr).2 (Real.sqrt_le_sqrt hru.le)
    have hdiv : |Real.log r| / √u ≤ |Real.log r| / √r := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
    exact hdiv.trans (le_add_of_nonneg_left
      (div_nonneg (by positivity : 0 ≤ 2 * |Real.log u| + Real.log 2) hsu.le))

end LargestTypicalDegrees
