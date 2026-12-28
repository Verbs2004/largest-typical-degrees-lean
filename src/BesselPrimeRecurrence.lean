/-
The symmetric first-derivative recurrence for integer-order Bessel functions.
-/
import BesselDerivative

noncomputable section

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Jacobi--Anger turns the derivative integral into the symmetric difference
of the neighboring Bessel orders. -/
theorem besselPrimeZC_eq (n : ℤ) (x : ℝ) :
    besselPrimeZC n x =
      ((besselJZ (n - 1) x : ℂ) - (besselJZ (n + 1) x : ℂ)) / 2 := by
  let E : ℝ → ℂ := fun θ => Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)
  let Ep : ℝ → ℂ := fun θ =>
    Complex.exp (((x * Real.sin θ - (n - 1) * θ : ℝ) : ℂ) * Complex.I)
  let Em : ℝ → ℂ := fun θ =>
    Complex.exp (((x * Real.sin θ - (n + 1) * θ : ℝ) : ℂ) * Complex.I)
  have hpoint (θ : ℝ) :
      (Real.sin θ : ℂ) * Complex.I * E θ = (Ep θ - Em θ) / 2 := by
    have hsin : (Real.sin θ : ℂ) * Complex.I =
        (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) / 2 := by
      rw [Complex.ofReal_sin, Complex.sin.eq_1]
      ring_nf
      simp [Complex.I_mul_I, pow_two]
      ring
    have hp : Complex.exp ((θ : ℂ) * Complex.I) * E θ = Ep θ := by
      dsimp [E, Ep]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hm : Complex.exp (-((θ : ℂ) * Complex.I)) * E θ = Em θ := by
      dsimp [E, Em]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      (Real.sin θ : ℂ) * Complex.I * E θ =
          (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) / 2 * E θ := by
            rw [hsin]
      _ = (Ep θ - Em θ) / 2 := by
        rw [div_mul_eq_mul_div, sub_mul, hp, hm]
  have hInt : (∫ θ in 0..2 * Real.pi, (Real.sin θ : ℂ) * Complex.I * E θ) =
      ((2 * (Real.pi : ℂ)) * (besselJZ (n - 1) x : ℂ) -
        (2 * (Real.pi : ℂ)) * (besselJZ (n + 1) x : ℂ)) / 2 := by
    have hEpI : IntervalIntegrable Ep volume 0 (2 * Real.pi) :=
      (by dsimp [Ep]; fun_prop : Continuous Ep).intervalIntegrable _ _
    have hEmI : IntervalIntegrable Em volume 0 (2 * Real.pi) :=
      (by dsimp [Em]; fun_prop : Continuous Em).intervalIntegrable _ _
    have hEp : (∫ θ in 0..2 * Real.pi, Ep θ) =
        (2 * (Real.pi : ℂ)) * (besselJZ (n - 1) x : ℂ) := by
      dsimp [Ep]
      simpa only [Int.cast_sub, Int.cast_one] using besselJZ_eq_two_pi_integral (n - 1) x
    have hEm : (∫ θ in 0..2 * Real.pi, Em θ) =
        (2 * (Real.pi : ℂ)) * (besselJZ (n + 1) x : ℂ) := by
      dsimp [Em]
      simpa only [Int.cast_add, Int.cast_one] using besselJZ_eq_two_pi_integral (n + 1) x
    calc
      (∫ θ in 0..2 * Real.pi, (Real.sin θ : ℂ) * Complex.I * E θ) =
          ∫ θ in 0..2 * Real.pi, (Ep θ - Em θ) / 2 := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        exact hpoint θ
      _ = ((∫ θ in 0..2 * Real.pi, Ep θ) - (∫ θ in 0..2 * Real.pi, Em θ)) / 2 := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hEpI hEmI]
      _ = _ := by rw [hEp, hEm]
  unfold besselPrimeZC
  change (2 * (Real.pi : ℂ))⁻¹ * (∫ θ in 0..2 * Real.pi,
    (Real.sin θ : ℂ) * Complex.I * E θ) = _
  rw [hInt]
  field_simp [Real.pi_ne_zero]

/-- Real form of the symmetric Bessel derivative recurrence. -/
theorem besselPrimeZ_eq (n : ℤ) (x : ℝ) :
    besselPrimeZ n x = (besselJZ (n - 1) x - besselJZ (n + 1) x) / 2 := by
  rw [besselPrimeZ, besselPrimeZC_eq]
  norm_num [Complex.div_re, Complex.sub_re, Complex.ofReal_re, Complex.normSq_apply]

/-- Derivative of `t ↦ J_n(2t)` at every integer order. -/
theorem hasDerivAt_besselJZ_two_mul (n : ℤ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => besselJZ n (2 * y))
      (besselJZ (n - 1) (2 * t) - besselJZ (n + 1) (2 * t)) t := by
  have hinner : HasDerivAt (fun y : ℝ => 2 * y) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h := (hasDerivAt_besselJZ n (2 * t)).comp t hinner
  rw [besselPrimeZ_eq] at h
  change HasDerivAt (fun y : ℝ => besselJZ n (2 * y))
    ((besselJZ (n - 1) (2 * t) - besselJZ (n + 1) (2 * t)) / 2 * 2) t at h
  convert h using 1 <;> ring

end LargestTypicalDegrees
