/-
The continuum logarithmic potential of the arcsine law.

This file proves the potential evaluation used in the first-variation lemma of
"The largest and typical degrees of the symmetric group".  The complex
one-point circle average is Mathlib's Jensen formula; the work here is the
quadratic change from that formula to the cosine parametrization.
-/
import Mathlib

open scoped BigOperators Topology Real
open Filter intervalIntegral
open Complex MeasureTheory

namespace LargestTypicalDegrees

/-- The quadratic factorization behind the arcsine logarithmic potential. -/
theorem abs_sub_two_mul_cos_eq_quadratic {t x : ℝ} (ht : 0 < t) {a b : ℂ}
    (hsum : a + b = ((x / t : ℝ) : ℂ)) (hprod : a * b = 1) (θ : ℝ) :
    |x - 2 * t * Real.cos θ| =
      t * ‖circleMap 0 1 θ - a‖ * ‖circleMap 0 1 θ - b‖ := by
  let z : ℂ := circleMap 0 1 θ
  let r : ℝ := x - 2 * t * Real.cos θ
  have hz : z ≠ 0 := by
    intro h
    have hn : ‖z‖ = 1 := by simp [z]
    rw [h, norm_zero] at hn
    norm_num at hn
  have hzn : ‖z‖ = 1 := by simp [z]
  have hz_inv : z + z⁻¹ = 2 * (Real.cos θ : ℂ) := by
    rw [Complex.inv_eq_conj hzn]
    simp only [z, circleMap, zero_add, Complex.exp_ofReal_mul_I, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    ring_nf
    simp
  have hrcast : (r : ℂ) = (x : ℂ) - (t : ℂ) * (2 * (Real.cos θ : ℂ)) := by
    simp only [r, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_cos]
    ring
  have hfactor : (r : ℂ) = -(t : ℂ) * z⁻¹ * (z - a) * (z - b) := by
    rw [hrcast, ← hz_inv]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [hz, htC]
    rw [mul_assoc (t : ℂ) (z - a) (z - b)]
    have hpoly : (z - a) * (z - b) = z ^ 2 - (a + b) * z + a * b := by ring
    rw [hpoly, hsum, hprod]
    push_cast
    field_simp [ht.ne']
    ring
  calc
    |x - 2 * t * Real.cos θ| = |r| := rfl
    _ = ‖(r : ℂ)‖ := by simp
    _ = ‖-(t : ℂ) * z⁻¹ * (z - a) * (z - b)‖ := congrArg norm hfactor
    _ = t * ‖circleMap 0 1 θ - a‖ * ‖circleMap 0 1 θ - b‖ := by
      simp only [norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht]
      rw [hzn]
      norm_num
      rfl


/-- Jensen's formula for a positive constant times two linear factors. -/
theorem circleAverage_log_const_mul_norm_quadratic {t : ℝ} (ht : 0 < t) (a b : ℂ) :
    Real.circleAverage (fun z => Real.log (t * ‖z - a‖ * ‖z - b‖)) 0 1 =
      Real.log t + log⁺ ‖a‖ + log⁺ ‖b‖ := by
  have heq : (fun z : ℂ => Real.log (t * ‖z - a‖ * ‖z - b‖)) =ᶠ[
      codiscreteWithin (Metric.sphere (0 : ℂ) |(1 : ℝ)|)]
      (fun z => Real.log t + Real.log ‖z - a‖ + Real.log ‖z - b‖) := by
    filter_upwards [compl_finite_mem_codiscreteWithin
      ((Set.finite_singleton b).insert a)] with z hz
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    have ha : ‖z - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.1)
    have hb : ‖z - b‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.2)
    rw [Real.log_mul (mul_ne_zero ht.ne' ha) hb, Real.log_mul ht.ne' ha]
  calc
    _ = Real.circleAverage
        (fun z : ℂ => Real.log t + Real.log ‖z - a‖ + Real.log ‖z - b‖) 0 1 :=
      Real.circleAverage_congr_codiscreteWithin heq one_ne_zero
    _ = _ := by
      rw [show (fun z : ℂ => Real.log t + Real.log ‖z - a‖ + Real.log ‖z - b‖) =
          (fun _ : ℂ => Real.log t) + (fun z => Real.log ‖z - a‖) +
            (fun z => Real.log ‖z - b‖) by rfl]
      rw [Real.circleAverage_add (by fun_prop) (by fun_prop),
        Real.circleAverage_add (by fun_prop) (by fun_prop)]
      simp only [Real.circleAverage_const, circleAverage_log_norm_sub_const_eq_posLog]


/-- The normalized logarithmic cosine integral. -/
noncomputable def cosineLogAverage (t x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi, Real.log |x - 2 * t * Real.cos θ|

/-- Evaluate the cosine average from any factorization of
`z² - (x/t)z + 1`. -/
theorem cosineLogAverage_eq_of_quadratic {t x : ℝ} (ht : 0 < t) {a b : ℂ}
    (hsum : a + b = ((x / t : ℝ) : ℂ)) (hprod : a * b = 1) :
    cosineLogAverage t x = Real.log t + log⁺ ‖a‖ + log⁺ ‖b‖ := by
  unfold cosineLogAverage
  have heq : (∫ θ in 0..2 * Real.pi, Real.log |x - 2 * t * Real.cos θ|) =
      ∫ θ in 0..2 * Real.pi,
        Real.log (t * ‖circleMap 0 1 θ - a‖ * ‖circleMap 0 1 θ - b‖) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact congrArg Real.log (abs_sub_two_mul_cos_eq_quadratic ht hsum hprod θ)
  rw [heq]
  simpa only [Real.circleAverage_def, smul_eq_mul] using
    circleAverage_log_const_mul_norm_quadratic ht a b

/-- The cosine average is even in the real observation point. -/
theorem cosineLogAverage_neg (t x : ℝ) :
    cosineLogAverage t (-x) = cosineLogAverage t x := by
  let g : ℝ → ℝ := fun θ => Real.log |x - 2 * t * Real.cos θ|
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro θ
    simp [g, Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq 0 Real.pi
  simp only [zero_add] at hshift
  unfold cosineLogAverage
  congr 1
  calc
    (∫ θ in 0..2 * Real.pi, Real.log |-x - 2 * t * Real.cos θ|) =
        ∫ θ in 0..2 * Real.pi, g (θ + Real.pi) := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      have hab : |-x - 2 * t * Real.cos θ| =
          |x - 2 * t * Real.cos (θ + Real.pi)| := by
        rw [Real.cos_add_pi,
          show -x - 2 * t * Real.cos θ = -(x + 2 * t * Real.cos θ) by ring,
          abs_neg]
        congr 1
        ring
      exact congrArg Real.log hab
    _ = ∫ θ in Real.pi..2 * Real.pi + Real.pi, g θ := by
      simpa only [zero_add] using
        (intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * Real.pi) g Real.pi)
    _ = ∫ θ in 0..2 * Real.pi, g θ := by
      rw [show 2 * Real.pi + Real.pi = Real.pi + 2 * Real.pi by ring]
      exact hshift.symm


/-- On the support of the arcsine law the logarithmic potential is constant. -/
theorem cosineLogAverage_of_nonneg_of_le {t x : ℝ} (ht : 0 < t)
    (hx : 0 ≤ x) (hx2 : x ≤ 2 * t) :
    cosineLogAverage t x = Real.log t := by
  let u : ℝ := x / (2 * t)
  let s : ℝ := √(1 - u ^ 2)
  let a : ℂ := (u : ℂ) + (s : ℂ) * Complex.I
  let b : ℂ := (u : ℂ) - (s : ℂ) * Complex.I
  have hu0 : 0 ≤ u := div_nonneg hx (by positivity)
  have hu1 : u ≤ 1 := (div_le_one (by positivity)).2 hx2
  have hs : s ^ 2 = 1 - u ^ 2 := by
    apply Real.sq_sqrt
    nlinarith [sq_nonneg u]
  have hsum : a + b = ((x / t : ℝ) : ℂ) := by
    calc
      a + b = 2 * (u : ℂ) := by dsimp [a, b]; ring
      _ = ((x / t : ℝ) : ℂ) := by
        norm_cast
        dsimp [u]
        field_simp [ht.ne']
  have hprod : a * b = 1 := by
    have hp : a * b = (u : ℂ) ^ 2 + (s : ℂ) ^ 2 := by
      calc
        a * b = (u : ℂ) ^ 2 - ((s : ℂ) * Complex.I) ^ 2 := by
          dsimp [a, b]
          ring
        _ = (u : ℂ) ^ 2 + (s : ℂ) ^ 2 := by
          rw [mul_pow, Complex.I_sq]
          ring
    rw [hp]
    norm_cast
    nlinarith
  have hna_sq : ‖a‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]
    simp [a, Complex.normSq_apply]
    nlinarith
  have hnb_sq : ‖b‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]
    simp [b, Complex.normSq_apply]
    nlinarith
  have hna : ‖a‖ = 1 := by nlinarith [norm_nonneg a]
  have hnb : ‖b‖ = 1 := by nlinarith [norm_nonneg b]
  rw [cosineLogAverage_eq_of_quadratic ht hsum hprod, hna, hnb]
  simp


/-- Outside the support, the potential gains exactly the arcosh term. -/
theorem cosineLogAverage_of_two_mul_lt {t x : ℝ} (ht : 0 < t)
    (hx2 : 2 * t < x) :
    cosineLogAverage t x = Real.log t + Real.arcosh (x / (2 * t)) := by
  let γ : ℝ := Real.arcosh (x / (2 * t))
  let R : ℝ := Real.exp γ
  have hden : 0 < 2 * t := by positivity
  have hu : 1 < x / (2 * t) := by
    apply (lt_div_iff₀ hden).2
    nlinarith
  have hγ : 0 < γ := Real.arcosh_pos hu
  have hRpos : 0 < R := Real.exp_pos γ
  have hR1 : 1 < R := by
    dsimp [R]
    rw [show (1 : ℝ) = Real.exp 0 by simp, Real.exp_lt_exp]
    exact hγ
  have hc : (R + R⁻¹) / 2 = x / (2 * t) := by
    have h := Real.cosh_arcosh hu.le
    rw [Real.cosh_eq, Real.exp_neg] at h
    exact h
  have hsum : (R : ℂ) + ((R⁻¹ : ℝ) : ℂ) = ((x / t : ℝ) : ℂ) := by
    norm_cast
    field_simp [ht.ne'] at hc ⊢
    nlinarith
  have hprod : (R : ℂ) * ((R⁻¹ : ℝ) : ℂ) = 1 := by
    norm_cast
    exact mul_inv_cancel₀ hRpos.ne'
  have hnormR : ‖(R : ℂ)‖ = R := by
    simp [Real.norm_eq_abs, abs_of_pos hRpos]
  have hnormr : ‖((R⁻¹ : ℝ) : ℂ)‖ = R⁻¹ := by
    simp [Real.norm_eq_abs, hRpos.le]
  have hposR : log⁺ ‖(R : ℂ)‖ = γ := by
    rw [hnormR, Real.posLog_eq_log (by rw [abs_of_nonneg hRpos.le]; exact hR1.le)]
    exact Real.log_exp γ
  have hposr : log⁺ ‖((R⁻¹ : ℝ) : ℂ)‖ = 0 := by
    apply (Real.posLog_eq_zero_iff _).2
    rw [hnormr, abs_of_pos (inv_pos.mpr hRpos)]
    exact (inv_le_one₀ hRpos).2 hR1.le
  rw [cosineLogAverage_eq_of_quadratic ht hsum hprod, hposR, hposr, add_zero]


/-- The full arcsine logarithmic-potential evaluation. -/
theorem cosineLogAverage_eq_log_add_arcosh {t : ℝ} (ht : 0 < t) (x : ℝ) :
    cosineLogAverage t x = Real.log t +
      if 2 * t < |x| then Real.arcosh (|x| / (2 * t)) else 0 := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    by_cases h : 2 * t < x
    · rw [if_pos h, cosineLogAverage_of_two_mul_lt ht h]
    · have hx2 : x ≤ 2 * t := le_of_not_gt h
      rw [if_neg h, cosineLogAverage_of_nonneg_of_le ht hx hx2, add_zero]
  · have hx' : x < 0 := lt_of_not_ge hx
    rw [← cosineLogAverage_neg t x, abs_of_neg hx']
    have hnx : 0 ≤ -x := by linarith
    by_cases h : 2 * t < -x
    · rw [if_pos h, cosineLogAverage_of_two_mul_lt ht h]
    · have hx2 : -x ≤ 2 * t := le_of_not_gt h
      rw [if_neg h, cosineLogAverage_of_nonneg_of_le ht hnx hx2, add_zero]

/-- Integer-site form of the potential identity used in the first variation. -/
theorem continuum_log_potential {t : ℝ} (ht : 0 < t) (i : ℤ) :
    (2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi,
        Real.log |(i : ℝ) - 2 * t * Real.cos θ| =
      Real.log t + if 2 * t < |(i : ℝ)| then
        Real.arcosh (|(i : ℝ)| / (2 * t)) else 0 := by
  simpa only [cosineLogAverage] using cosineLogAverage_eq_log_add_arcosh ht (i : ℝ)

/-- The exterior correction in the paper's `γ_i` convention. -/
noncomputable def arcsinePotentialCorrection (t x : ℝ) : ℝ :=
  if |x| ≤ 2 * t then 0 else Real.arcosh (|x| / (2 * t))

theorem cosineLogAverage_eq_log_add_correction {t : ℝ} (ht : 0 < t) (x : ℝ) :
    cosineLogAverage t x = Real.log t + arcsinePotentialCorrection t x := by
  rw [cosineLogAverage_eq_log_add_arcosh ht]
  unfold arcsinePotentialCorrection
  by_cases h : 2 * t < |x|
  · rw [if_pos h, if_neg (not_le.mpr h)]
  · rw [if_neg h, if_pos (le_of_not_gt h), add_zero]

end LargestTypicalDegrees
