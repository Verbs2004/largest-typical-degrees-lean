/-
Derivative of the integer-order Bessel function, via Jacobi--Anger.
-/
import BesselWeightedOscillatory

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Complex form of the Bessel derivative, normalized by `2π`. -/
noncomputable def besselPrimeZC (n : ℤ) (x : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ *
    ∫ θ in 0..2 * Real.pi, (Real.sin θ : ℂ) * Complex.I *
      Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)

/-- The derivative is the real part of `besselPrimeZC`. -/
noncomputable def besselPrimeZ (n : ℤ) (x : ℝ) : ℝ := (besselPrimeZC n x).re

/-- Differentiation of the full Jacobi--Anger integral. -/
lemma hasDerivAt_integral_besselPhase (n : ℤ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ θ in 0..2 * Real.pi,
      Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I))
      (∫ θ in 0..2 * Real.pi, (Real.sin θ : ℂ) * Complex.I *
        Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)) x := by
  let F : ℝ → ℝ → ℂ := fun x θ =>
    Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)
  let F' : ℝ → ℝ → ℂ := fun x θ => (Real.sin θ : ℂ) * Complex.I * F x θ
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := 0) (b := 2 * Real.pi) (x₀ := x) (F := F) (F' := F')
    (bound := fun _ => 1) (s := Set.univ) (μ := volume) Filter.univ_mem
    (by
      filter_upwards [] with y
      exact (by fun_prop : Continuous (F y)).aestronglyMeasurable)
    ((by fun_prop : Continuous (F x)).intervalIntegrable _ _)
    (by fun_prop : Continuous (F' x)).aestronglyMeasurable
    (by
      filter_upwards [] with θ hθ y hy
      dsimp only [F', F]
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, mul_one]
      exact Real.abs_sin_le_one θ)
    (intervalIntegrable_const)
    (by
      filter_upwards [] with θ hθ y hy
      have hr : HasDerivAt (fun y : ℝ => y * Real.sin θ - n * θ) (Real.sin θ) y := by
        simpa only [id_eq, one_mul] using
          ((hasDerivAt_id y).mul_const (Real.sin θ)).sub_const (n * θ)
      have hc := (hr.ofReal_comp.mul_const Complex.I).cexp
      rw [show F' y θ = F y θ * ((Real.sin θ : ℂ) * Complex.I) by
        dsimp only [F', F]
        ring]
      exact hc)
  exact h.2

/-- The complex Bessel derivative really is the derivative of `besselJZ`. -/
theorem hasDerivAt_besselJZ_complex (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (besselJZ n y : ℂ)) (besselPrimeZC n x) x := by
  have hI := hasDerivAt_integral_besselPhase n x
  have hscaled : HasDerivAt (fun y : ℝ => (2 * (Real.pi : ℂ)) * (besselJZ n y : ℂ))
      ((2 * (Real.pi : ℂ)) * besselPrimeZC n x) x := by
    have hder : (2 * (Real.pi : ℂ)) * besselPrimeZC n x =
        ∫ θ in 0..2 * Real.pi, (Real.sin θ : ℂ) * Complex.I *
          Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp [besselPrimeZC]
      field_simp [Real.pi_ne_zero]
      apply intervalIntegral.integral_congr
      intro θ hθ
      push_cast
      ring
    rw [hder]
    apply hI.congr_of_eventuallyEq
    filter_upwards [] with y
    exact (besselJZ_eq_two_pi_integral n y).symm
  have h := hscaled.div_const (2 * (Real.pi : ℂ))
  have hfun : (fun y : ℝ => ((2 * (Real.pi : ℂ)) * (besselJZ n y : ℂ)) /
      (2 * (Real.pi : ℂ))) = (fun y : ℝ => (besselJZ n y : ℂ)) := by
    funext y
    field_simp [Real.pi_ne_zero]
  rw [hfun] at h
  have hder : (2 * (Real.pi : ℂ)) * besselPrimeZC n x / (2 * (Real.pi : ℂ)) =
      besselPrimeZC n x := by
    field_simp [Real.pi_ne_zero]
  rw [hder] at h
  exact h

/-- The real Bessel derivative is `besselPrimeZ`. -/
theorem hasDerivAt_besselJZ (n : ℤ) (x : ℝ) :
    HasDerivAt (besselJZ n) (besselPrimeZ n x) x := by
  have h := (Complex.reCLM.hasFDerivAt).comp x (hasDerivAt_besselJZ_complex n x).hasFDerivAt
  have hr := h.hasDerivAt
  simpa [Function.comp_def, besselPrimeZ] using hr

/-- Half-period reflection for the derivative integrand. -/
lemma norm_besselPrimePhase_full_le_two_zero_pi (n : ℤ) (t : ℝ) :
    ‖∫ θ in 0..2 * Real.pi, (Real.sin θ : ℂ) * Complex.I *
      Complex.exp (((2 * t * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ ≤
    2 * ‖∫ θ in 0..Real.pi, (Real.sin θ : ℂ) * Complex.I *
      Complex.exp (((2 * t * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ := by
  let F : ℝ → ℂ := fun θ => (Real.sin θ : ℂ) * Complex.I *
    Complex.exp (((2 * t * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)
  have hpoint (θ : ℝ) : F (2 * Real.pi - θ) = (starRingEnd ℂ) (F θ) := by
    let z : ℂ := (((2 * t * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)
    have harg : (((2 * t * Real.sin (2 * Real.pi - θ) - (n : ℝ) * (2 * Real.pi - θ) : ℝ) : ℂ) *
        Complex.I) = -z - (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [Real.sin_two_pi_sub]
      dsimp [z]
      push_cast
      ring
    change (Real.sin (2 * Real.pi - θ) : ℂ) * Complex.I *
      Complex.exp (((2 * t * Real.sin (2 * Real.pi - θ) - (n : ℝ) * (2 * Real.pi - θ) : ℝ) : ℂ) *
        Complex.I) = _
    have hexp : Complex.exp (((2 * t * Real.sin (2 * Real.pi - θ) - (n : ℝ) *
        (2 * Real.pi - θ) : ℝ) : ℂ) * Complex.I) =
        (starRingEnd ℂ) (Complex.exp z) := by
      rw [harg, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
      have hz : -z = (starRingEnd ℂ) z := by
        dsimp [z]
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hz, Complex.exp_conj]
    rw [hexp, Real.sin_two_pi_sub]
    simp only [Complex.ofReal_neg, Complex.ofReal_sin]
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I]
    dsimp [z]
    push_cast
    ring
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have hcomp := intervalIntegral.integral_comp_sub_left F (2 * Real.pi) (a := 0) (b := Real.pi)
  have hsub : (∫ θ in Real.pi..2 * Real.pi, F θ) =
      ∫ θ in 0..Real.pi, (starRingEnd ℂ) (F θ) := by
    calc
      (∫ θ in Real.pi..2 * Real.pi, F θ) = ∫ θ in 0..Real.pi, F (2 * Real.pi - θ) := by
        simpa only [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] using hcomp.symm
      _ = ∫ θ in 0..Real.pi, (starRingEnd ℂ) (F θ) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        exact hpoint θ
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) 0 Real.pi) (hF.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  change ‖∫ θ in 0..2 * Real.pi, F θ‖ ≤ _
  rw [← hsplit, hsub, intervalIntegral.intervalIntegral_conj]
  calc
    ‖(∫ θ in 0..Real.pi, F θ) + (starRingEnd ℂ) (∫ θ in 0..Real.pi, F θ)‖ ≤
        ‖∫ θ in 0..Real.pi, F θ‖ + ‖(starRingEnd ℂ) (∫ θ in 0..Real.pi, F θ)‖ :=
      norm_add_le _ _
    _ = 2 * ‖∫ θ in 0..Real.pi, F θ‖ := by simp; ring

/-- Half-period control of the complex Bessel derivative. -/
lemma norm_besselPrimeZC_two_mul_le_zero_pi (n : ℤ) {t B : ℝ}
    (hB : ‖∫ θ in 0..Real.pi, (Real.sin θ : ℂ) * Complex.I *
      Complex.exp (((2 * t * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ ≤ B) :
    ‖besselPrimeZC n (2 * t)‖ ≤ B / Real.pi := by
  have hfull := norm_besselPrimePhase_full_le_two_zero_pi n t
  have hrep : (∫ θ in 0..2 * Real.pi, (Real.sin θ : ℂ) * Complex.I *
      Complex.exp (((2 * t * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)) =
      (2 * (Real.pi : ℂ)) * besselPrimeZC n (2 * t) := by
    dsimp [besselPrimeZC]
    field_simp [Real.pi_ne_zero]
    apply intervalIntegral.integral_congr
    intro θ hθ
    push_cast
    ring
  rw [hrep] at hfull
  have hnorm : ‖(2 * (Real.pi : ℂ)) * besselPrimeZC n (2 * t)‖ =
      2 * Real.pi * ‖besselPrimeZC n (2 * t)‖ := by
    simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hnorm] at hfull
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  apply le_of_mul_le_mul_left (a := 2 * Real.pi) ?_ (by positivity : 0 < 2 * Real.pi)
  calc
    2 * Real.pi * ‖besselPrimeZC n (2 * t)‖ ≤
        2 * ‖∫ θ in 0..Real.pi, (Real.sin θ : ℂ) * Complex.I *
          Complex.exp (((2 * t * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ := hfull
    _ ≤ 2 * B := by gcongr
    _ = 2 * Real.pi * (B / Real.pi) := by field_simp [Real.pi_ne_zero]

/-- Real-part norm is dominated by the complex norm. -/
lemma norm_besselPrimeZ_le_norm_besselPrimeZC (n : ℤ) (x : ℝ) :
    ‖besselPrimeZ n x‖ ≤ ‖besselPrimeZC n x‖ := by
  exact Complex.abs_re_le_norm _

end LargestTypicalDegrees
