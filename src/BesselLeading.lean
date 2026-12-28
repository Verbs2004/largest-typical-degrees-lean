/-
Leading large-argument formulas for the actual Bessel functions `J₀` and `J₁`.
-/
import BesselStationaryIntegral

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

lemma continuousOn_stationaryAmp0 : ContinuousOn stationaryAmp0 (Set.uIcc 0 1) := by
  intro x hx
  exact (contDiffAt_stationaryAmp0 hx).continuousAt.continuousWithinAt

lemma continuousOn_stationaryAmp1 : ContinuousOn stationaryAmp1 (Set.uIcc 0 1) := by
  intro x hx
  exact (contDiffAt_stationaryAmp1 hx).continuousAt.continuousWithinAt

lemma integral_shifted_re (A : ℝ → ℝ) (hA : ContinuousOn A (Set.uIcc 0 1)) (a : ℝ) :
    (∫ v in 0..1, (A v : ℂ) * shiftedExp a v).re =
      ∫ v in 0..1, A v * Real.cos (a * (1 - v ^ 2)) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hfi : IntegrableOn (fun v : ℝ => (A v : ℂ) * shiftedExp a v)
      (Set.Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (Complex.continuous_ofReal.comp_continuousOn hA).mul
      (HasDerivAt.continuousOn (fun x hx => hasDerivAt_shiftedExp a x)) |>.intervalIntegrable
  have hre := integral_re hfi
  change (∫ v in Set.Ioc 0 1, ((A v : ℂ) * shiftedExp a v).re) =
    (∫ v in Set.Ioc 0 1, (A v : ℂ) * shiftedExp a v).re at hre
  rw [← hre, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply intervalIntegral.integral_congr
  intro v hv
  change ((A v : ℂ) * Complex.exp (((a * (1 - v ^ 2) : ℝ) : ℂ) * Complex.I)).re =
    A v * Real.cos (a * (1 - v ^ 2))
  rw [Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    zero_add]
  simp

lemma integral_shifted_im (A : ℝ → ℝ) (hA : ContinuousOn A (Set.uIcc 0 1)) (a : ℝ) :
    (∫ v in 0..1, (A v : ℂ) * shiftedExp a v).im =
      ∫ v in 0..1, A v * Real.sin (a * (1 - v ^ 2)) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hfi : IntegrableOn (fun v : ℝ => (A v : ℂ) * shiftedExp a v)
      (Set.Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (Complex.continuous_ofReal.comp_continuousOn hA).mul
      (HasDerivAt.continuousOn (fun x hx => hasDerivAt_shiftedExp a x)) |>.intervalIntegrable
  have him := integral_im hfi
  change (∫ v in Set.Ioc 0 1, ((A v : ℂ) * shiftedExp a v).im) =
    (∫ v in Set.Ioc 0 1, (A v : ℂ) * shiftedExp a v).im at him
  rw [← him, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply intervalIntegral.integral_congr
  intro v hv
  change ((A v : ℂ) * Complex.exp (((a * (1 - v ^ 2) : ℝ) : ℂ) * Complex.I)).im =
    A v * Real.sin (a * (1 - v ^ 2))
  rw [Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add,
    zero_mul]
  simp

lemma besselJ_zero_stationary (a : ℝ) :
    besselJ 0 a = (2 * Real.sqrt 2 / Real.pi) *
      (∫ v in 0..1, (stationaryAmp0 v : ℂ) * shiftedExp a v).re := by
  rw [besselJ_zero_raw]
  have hscale : (∫ v in 0..1, besselRawAmp0 v * Real.cos (a * (1 - v ^ 2))) =
      Real.sqrt 2 * ∫ v in 0..1, stationaryAmp0 v * Real.cos (a * (1 - v ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v hv
    change (2 / Real.sqrt (2 - v ^ 2)) * Real.cos (a * (1 - v ^ 2)) = _
    rw [stationary_scaling hv]
    ring
  rw [hscale, ← integral_shifted_re stationaryAmp0 continuousOn_stationaryAmp0 a]
  ring

lemma besselJ_one_stationary (a : ℝ) :
    besselJ 1 a = (2 * Real.sqrt 2 / Real.pi) *
      (∫ v in 0..1, (stationaryAmp1 v : ℂ) * shiftedExp a v).im := by
  rw [besselJ_one_raw]
  have hscale : (∫ v in 0..1, besselRawAmp1 v * Real.sin (a * (1 - v ^ 2))) =
      Real.sqrt 2 * ∫ v in 0..1, stationaryAmp1 v * Real.sin (a * (1 - v ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp [besselRawAmp1, besselRawAmp0, stationaryAmp1]
    rw [stationary_scaling hv]
    ring
  rw [hscale, ← integral_shifted_im stationaryAmp1 continuousOn_stationaryAmp1 a]
  ring

lemma shiftedImproper_re {a : ℝ} (ha : 0 < a) :
    (shiftedImproper a).re = Real.sqrt (Real.pi / a) / 2 * Real.cos (a - Real.pi / 4) := by
  rw [shiftedImproper, fresnelImproper_eq_polar ha]
  have he : Complex.exp ((a : ℂ) * Complex.I) *
      Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) =
      Complex.exp (((a - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← mul_assoc, show Complex.exp ((a : ℂ) * Complex.I) * ((Real.sqrt (Real.pi / a) : ℂ) / 2) *
      Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) =
    ((Real.sqrt (Real.pi / a) : ℂ) / 2) *
      (Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I)) by ring,
    he, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    zero_add]
  simp

lemma shiftedImproper_im {a : ℝ} (ha : 0 < a) :
    (shiftedImproper a).im = Real.sqrt (Real.pi / a) / 2 * Real.sin (a - Real.pi / 4) := by
  rw [shiftedImproper, fresnelImproper_eq_polar ha]
  have he : Complex.exp ((a : ℂ) * Complex.I) *
      Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) =
      Complex.exp (((a - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← mul_assoc, show Complex.exp ((a : ℂ) * Complex.I) * ((Real.sqrt (Real.pi / a) : ℂ) / 2) *
      Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) =
    ((Real.sqrt (Real.pi / a) : ℂ) / 2) *
      (Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I)) by ring,
    he, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add,
    zero_mul]
  simp

lemma bessel_leading_const {a : ℝ} (ha : 0 < a) :
    (2 * Real.sqrt 2 / Real.pi) * (Real.sqrt (Real.pi / a) / 2) =
      Real.sqrt (2 / (Real.pi * a)) := by
  rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Real.sqrt_mul Real.pi_pos.le]
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hsp2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  field_simp [Real.pi_ne_zero, ne_of_gt hsa, ne_of_gt hsp]
  nlinarith

/-- Actual leading `J₀` formula with the sharp `a⁻³/²` error scale. -/
theorem besselJ_zero_leading_bigO :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a →
      |besselJ 0 a - Real.sqrt (2 / (Real.pi * a)) * Real.cos (a - Real.pi / 4)| ≤
        C / (a * Real.sqrt a) := by
  obtain ⟨C, hC, hbound⟩ := shiftedResidual_re_im_bigO stationaryAmp0 stationaryU0
    (deriv stationaryU0) (deriv (deriv stationaryU0))
    (fun x hx => stationaryAmp0_sub_one hx) (fun x hx => hasDerivAt_stationaryU0 hx)
    (fun x hx => hasDerivAt_deriv_stationaryU0 hx)
    continuousOn_deriv_stationaryU0 stationaryU0_zero
  refine ⟨(2 * Real.sqrt 2 / Real.pi) * C, by positivity, ?_⟩
  intro a ha1
  have ha : 0 < a := zero_lt_one.trans_le ha1
  have hb := (hbound a ha1).1
  rw [besselJ_zero_stationary]
  let D : ℂ := (∫ v in 0..1, (stationaryAmp0 v : ℂ) * shiftedExp a v) - shiftedImproper a
  have hdecomp : (∫ v in 0..1, (stationaryAmp0 v : ℂ) * shiftedExp a v).re =
      D.re + (shiftedImproper a).re := by dsimp [D]; simp
  rw [hdecomp, shiftedImproper_re ha]
  have hconst := bessel_leading_const ha
  calc
    |(2 * Real.sqrt 2 / Real.pi) * (D.re + Real.sqrt (Real.pi / a) / 2 *
        Real.cos (a - Real.pi / 4)) - Real.sqrt (2 / (Real.pi * a)) *
        Real.cos (a - Real.pi / 4)| =
        (2 * Real.sqrt 2 / Real.pi) * |D.re| := by
      rw [mul_add, ← mul_assoc, hconst]
      have hpos : 0 < 2 * Real.sqrt 2 / Real.pi := by positivity
      rw [show (2 * Real.sqrt 2 / Real.pi) * D.re +
          Real.sqrt (2 / (Real.pi * a)) * Real.cos (a - Real.pi / 4) -
          Real.sqrt (2 / (Real.pi * a)) * Real.cos (a - Real.pi / 4) =
          (2 * Real.sqrt 2 / Real.pi) * D.re by ring,
        abs_mul, abs_of_pos hpos]
    _ ≤ (2 * Real.sqrt 2 / Real.pi) * (C / (a * Real.sqrt a)) := by
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ((2 * Real.sqrt 2 / Real.pi) * C) / (a * Real.sqrt a) := by ring

/-- Actual leading `J₁` formula with the sharp `a⁻³/²` error scale. -/
theorem besselJ_one_leading_bigO :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a →
      |besselJ 1 a - Real.sqrt (2 / (Real.pi * a)) * Real.sin (a - Real.pi / 4)| ≤
        C / (a * Real.sqrt a) := by
  obtain ⟨C, hC, hbound⟩ := shiftedResidual_re_im_bigO stationaryAmp1 stationaryU1
    (deriv stationaryU1) (deriv (deriv stationaryU1))
    (fun x hx => stationaryAmp1_sub_one hx) (fun x hx => hasDerivAt_stationaryU1 hx)
    (fun x hx => hasDerivAt_deriv_stationaryU1 hx)
    continuousOn_deriv_stationaryU1 stationaryU1_zero
  refine ⟨(2 * Real.sqrt 2 / Real.pi) * C, by positivity, ?_⟩
  intro a ha1
  have ha : 0 < a := zero_lt_one.trans_le ha1
  have hb := (hbound a ha1).2
  rw [stationaryAmp1_one] at hb
  simp only [zero_div, sub_zero] at hb
  rw [besselJ_one_stationary]
  let D : ℂ := (∫ v in 0..1, (stationaryAmp1 v : ℂ) * shiftedExp a v) - shiftedImproper a
  have hdecomp : (∫ v in 0..1, (stationaryAmp1 v : ℂ) * shiftedExp a v).im =
      D.im + (shiftedImproper a).im := by dsimp [D]; simp
  rw [hdecomp, shiftedImproper_im ha]
  have hconst := bessel_leading_const ha
  calc
    |(2 * Real.sqrt 2 / Real.pi) * (D.im + Real.sqrt (Real.pi / a) / 2 *
        Real.sin (a - Real.pi / 4)) - Real.sqrt (2 / (Real.pi * a)) *
        Real.sin (a - Real.pi / 4)| =
        (2 * Real.sqrt 2 / Real.pi) * |D.im| := by
      rw [mul_add, ← mul_assoc, hconst]
      have hpos : 0 < 2 * Real.sqrt 2 / Real.pi := by positivity
      rw [show (2 * Real.sqrt 2 / Real.pi) * D.im +
          Real.sqrt (2 / (Real.pi * a)) * Real.sin (a - Real.pi / 4) -
          Real.sqrt (2 / (Real.pi * a)) * Real.sin (a - Real.pi / 4) =
          (2 * Real.sqrt 2 / Real.pi) * D.im by ring,
        abs_mul, abs_of_pos hpos]
    _ ≤ (2 * Real.sqrt 2 / Real.pi) * (C / (a * Real.sqrt a)) := by
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ((2 * Real.sqrt 2 / Real.pi) * C) / (a * Real.sqrt a) := by ring

end LargestTypicalDegrees
