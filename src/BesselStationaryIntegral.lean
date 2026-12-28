/-
Jacobi--Anger and arcsin-change-of-variables input for leading Bessel formulas.
-/
import BesselOscillatory
import BesselStationaryAmplitude

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

lemma integral_cos_sine_full (a : ℝ) :
    (∫ θ in 0..2 * Real.pi, Real.cos (a * Real.sin θ)) =
      2 * Real.pi * besselJ 0 a := by
  have h := congrArg Complex.re (besselJZ_eq_two_pi_integral (0 : ℤ) a)
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at h
  have hfi : IntegrableOn (fun θ : ℝ =>
      Complex.exp (((a * Real.sin θ - (0 : ℤ) * θ : ℝ) : ℂ) * Complex.I))
      (Set.Ioc 0 (2 * Real.pi)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact (by fun_prop : Continuous (fun θ : ℝ =>
      Complex.exp (((a * Real.sin θ - (0 : ℤ) * θ : ℝ) : ℂ) * Complex.I))).intervalIntegrable _ _
  have hre := integral_re hfi
  change (∫ θ in Set.Ioc 0 (2 * Real.pi),
      (Complex.exp (((a * Real.sin θ - (0 : ℤ) * θ : ℝ) : ℂ) * Complex.I)).re) =
    (∫ θ in Set.Ioc 0 (2 * Real.pi),
      Complex.exp (((a * Real.sin θ - (0 : ℤ) * θ : ℝ) : ℂ) * Complex.I)).re at hre
  rw [← hre] at h
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at h
  have hfun : (fun θ : ℝ =>
      (Complex.exp (((a * Real.sin θ - (0 : ℤ) * θ : ℝ) : ℂ) * Complex.I)).re) =
      (fun θ => Real.cos (a * Real.sin θ)) := by
    funext θ
    rw [Complex.exp_ofReal_mul_I]
    simp only [← Complex.ofReal_sin, ← Complex.ofReal_mul, Complex.cos_ofReal_re,
      Complex.sin_ofReal_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
      sub_zero, zero_add, neg_zero]
    simp
  rw [hfun] at h
  simpa [besselJZ] using h

lemma integral_sin_sin_full (a : ℝ) :
    (∫ θ in 0..2 * Real.pi, Real.sin θ * Real.sin (a * Real.sin θ)) =
      2 * Real.pi * besselJ 1 a := by
  have h := congrArg Complex.re (integral_sin_I_exp_sin_eq_neg_two_pi_besselJ_one a)
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at h
  have hfi : IntegrableOn (fun θ : ℝ => (Real.sin θ : ℂ) * Complex.I *
      Complex.exp ((a * Real.sin θ : ℝ) * Complex.I)) (Set.Ioc 0 (2 * Real.pi)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact (by fun_prop : Continuous (fun θ : ℝ => (Real.sin θ : ℂ) * Complex.I *
      Complex.exp ((a * Real.sin θ : ℝ) * Complex.I))).intervalIntegrable _ _
  have hre := integral_re hfi
  change (∫ θ in Set.Ioc 0 (2 * Real.pi),
      ((Real.sin θ : ℂ) * Complex.I * Complex.exp ((a * Real.sin θ : ℝ) * Complex.I)).re) =
    (∫ θ in Set.Ioc 0 (2 * Real.pi),
      (Real.sin θ : ℂ) * Complex.I * Complex.exp ((a * Real.sin θ : ℝ) * Complex.I)).re at hre
  rw [← hre] at h
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at h
  have hfun : (fun θ : ℝ =>
      ((Real.sin θ : ℂ) * Complex.I * Complex.exp ((a * Real.sin θ : ℝ) * Complex.I)).re) =
      (fun θ => -(Real.sin θ * Real.sin (a * Real.sin θ))) := by
    funext θ
    rw [Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, zero_add,
      neg_mul, one_mul]
    ring
  rw [hfun] at h
  rw [intervalIntegral.integral_neg] at h
  simpa [besselJZ] using h

lemma integral_two_pi_eq_four_half (f : ℝ → ℝ) (hf : Continuous f)
    (h2pi : ∀ θ, f (2 * Real.pi - θ) = f θ) (hpi : ∀ θ, f (Real.pi - θ) = f θ) :
    (∫ θ in 0..2 * Real.pi, f θ) = 4 * ∫ θ in 0..Real.pi / 2, f θ := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 Real.pi)
    (hf.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have hsecond : (∫ θ in Real.pi..2 * Real.pi, f θ) = ∫ θ in 0..Real.pi, f θ := by
    calc
      (∫ θ in Real.pi..2 * Real.pi, f θ) = ∫ θ in 0..Real.pi, f (2 * Real.pi - θ) := by
        simpa only [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] using
          (intervalIntegral.integral_comp_sub_left f (2 * Real.pi) (a := 0) (b := Real.pi)).symm
      _ = ∫ θ in 0..Real.pi, f θ := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        exact h2pi θ
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hf.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
  have hsecond2 : (∫ θ in Real.pi / 2..Real.pi, f θ) = ∫ θ in 0..Real.pi / 2, f θ := by
    calc
      (∫ θ in Real.pi / 2..Real.pi, f θ) = ∫ θ in 0..Real.pi / 2, f (Real.pi - θ) := by
        simpa only [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] using
          (intervalIntegral.integral_comp_sub_left f Real.pi (a := 0) (b := Real.pi / 2)).symm
      _ = ∫ θ in 0..Real.pi / 2, f θ := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        exact hpi θ
  rw [← hsplit, hsecond, ← hsplit2, hsecond2]
  ring

/-- The substitution `θ = arcsin (1-v²)` on the quarter period. -/
noncomputable def arcsinQuadratic (v : ℝ) : ℝ := Real.arcsin (1 - v ^ 2)

lemma integral_arcsinQuadratic_substitution (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ θ in 0..Real.pi / 2, g θ) =
      ∫ v in 0..1, g (arcsinQuadratic v) * (2 / Real.sqrt (2 - v ^ 2)) := by
  let f : ℝ → ℝ := arcsinQuadratic
  let f' : ℝ → ℝ := fun v => -(2 / Real.sqrt (2 - v ^ 2))
  have hf : ContinuousOn f (Set.uIcc 0 1) := by
    exact Real.continuous_arcsin.comp_continuousOn (by fun_prop)
  have hff' : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivWithinAt f (f' x) (Set.Ioi x) x := by
    intro x hx
    simp only [min_eq_left zero_le_one, max_eq_right zero_le_one, Set.mem_Ioo] at hx
    have hp : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * x) x := by
      have h := (hasDerivAt_pow 2 x).const_sub 1
      convert! h using 1 <;> ring
    have hx2 : 0 < 2 - x ^ 2 := by nlinarith [sq_nonneg x, hx.2]
    have hArc := (Real.hasDerivAt_arcsin (x := 1 - x ^ 2)
      (by nlinarith [sq_nonneg x, hx.2]) (by nlinarith [sq_nonneg x, hx.1])).comp x hp
    have hs : HasDerivAt f ((1 / Real.sqrt (1 - (1 - x ^ 2) ^ 2)) * (-2 * x)) x := hArc
    have hsqrt : Real.sqrt (1 - (1 - x ^ 2) ^ 2) = x * Real.sqrt (2 - x ^ 2) := by
      rw [show 1 - (1 - x ^ 2) ^ 2 = x ^ 2 * (2 - x ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.1.le]
    have hs' : HasDerivAt f (f' x) x := by
      convert hs using 1
      dsimp [f']
      rw [hsqrt]
      field_simp [ne_of_gt hx.1, ne_of_gt (Real.sqrt_pos.2 hx2)]
    exact hs'.hasDerivWithinAt
  have hf' : ContinuousOn f' (Set.uIcc 0 1) := by
    apply ContinuousOn.neg
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuous_sqrt.comp_continuousOn (by fun_prop)
    · intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      have hx2 : 0 < 2 - x ^ 2 := by
        have hxx : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
        nlinarith
      exact ne_of_gt (Real.sqrt_pos.2 hx2)
  have hcomp := intervalIntegral.integral_comp_mul_deriv'' hf hff' hf' hg.continuousOn
  norm_num [f, f', arcsinQuadratic, Real.arcsin_zero, Real.arcsin_one] at hcomp
  rw [show (∫ θ in Real.pi / 2..0, g θ) = -(∫ θ in 0..Real.pi / 2, g θ) from
    intervalIntegral.integral_symm _ _] at hcomp
  change (∫ θ in 0..Real.pi / 2, g θ) =
    ∫ v in 0..1, g (Real.arcsin (1 - v ^ 2)) * (2 / Real.sqrt (2 - v ^ 2))
  linear_combination hcomp

/-- Raw zero-order amplitude produced by the arcsin substitution. -/
noncomputable def besselRawAmp0 (v : ℝ) : ℝ := 2 / Real.sqrt (2 - v ^ 2)

/-- Raw first-order amplitude produced by the arcsin substitution. -/
noncomputable def besselRawAmp1 (v : ℝ) : ℝ := (1 - v ^ 2) * besselRawAmp0 v

lemma besselJ_zero_quarter (a : ℝ) :
    besselJ 0 a = (2 / Real.pi) * ∫ θ in 0..Real.pi / 2, Real.cos (a * Real.sin θ) := by
  have hfull := integral_cos_sine_full a
  have hhalf := integral_two_pi_eq_four_half (fun θ => Real.cos (a * Real.sin θ))
    (by fun_prop) (fun θ => by rw [Real.sin_two_pi_sub, mul_neg, Real.cos_neg])
    (fun θ => by rw [Real.sin_pi_sub])
  rw [hhalf] at hfull
  have hp := Real.pi_pos
  field_simp [hp.ne']
  ring_nf at hfull ⊢
  simp only [mul_comm] at hfull ⊢
  linear_combination -hfull / 2

lemma besselJ_one_quarter (a : ℝ) :
    besselJ 1 a = (2 / Real.pi) * ∫ θ in 0..Real.pi / 2,
      Real.sin θ * Real.sin (a * Real.sin θ) := by
  have hfull := integral_sin_sin_full a
  have hhalf := integral_two_pi_eq_four_half
    (fun θ => Real.sin θ * Real.sin (a * Real.sin θ)) (by fun_prop)
    (fun θ => by rw [Real.sin_two_pi_sub]; simp [Real.sin_neg])
    (fun θ => by rw [Real.sin_pi_sub])
  rw [hhalf] at hfull
  have hp := Real.pi_pos
  field_simp [hp.ne']
  ring_nf at hfull ⊢
  simp only [mul_comm] at hfull ⊢
  linear_combination -hfull / 2

lemma besselJ_zero_raw (a : ℝ) :
    besselJ 0 a = (2 / Real.pi) * ∫ v in 0..1,
      besselRawAmp0 v * Real.cos (a * (1 - v ^ 2)) := by
  rw [besselJ_zero_quarter]
  rw [integral_arcsinQuadratic_substitution (fun θ => Real.cos (a * Real.sin θ)) (by fun_prop)]
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
  have hx2 : v ^ 2 ≤ 1 := by nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hv.2)]
  change Real.cos (a * Real.sin (Real.arcsin (1 - v ^ 2))) *
    (2 / Real.sqrt (2 - v ^ 2)) = besselRawAmp0 v * Real.cos (a * (1 - v ^ 2))
  rw [Real.sin_arcsin (by nlinarith) (by nlinarith)]
  dsimp [besselRawAmp0]
  ring

lemma besselJ_one_raw (a : ℝ) :
    besselJ 1 a = (2 / Real.pi) * ∫ v in 0..1,
      besselRawAmp1 v * Real.sin (a * (1 - v ^ 2)) := by
  rw [besselJ_one_quarter]
  rw [integral_arcsinQuadratic_substitution
    (fun θ => Real.sin θ * Real.sin (a * Real.sin θ)) (by fun_prop)]
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
  have hx2 : v ^ 2 ≤ 1 := by nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hv.2)]
  change Real.sin (Real.arcsin (1 - v ^ 2)) *
      Real.sin (a * Real.sin (Real.arcsin (1 - v ^ 2))) *
      (2 / Real.sqrt (2 - v ^ 2)) =
    besselRawAmp1 v * Real.sin (a * (1 - v ^ 2))
  rw [Real.sin_arcsin (by nlinarith) (by nlinarith)]
  dsimp [besselRawAmp1, besselRawAmp0]
  ring

end LargestTypicalDegrees
