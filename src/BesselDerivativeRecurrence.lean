/-
The derivative recurrence for the actual integer-order Bessel functions.

The proof is a direct Jacobi--Anger calculation.  It supplies the analytic
input used to transfer unweighted estimates to large-distance derivatives.
-/
import BesselDerivative

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

lemma exp_besselPhase_pred_sub_succ (n : ℤ) (x θ : ℝ) :
    Complex.exp (((x * Real.sin θ - ((n - 1 : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((x * Real.sin θ - ((n + 1 : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
    2 * ((Real.sin θ : ℂ) * Complex.I) *
      Complex.exp (((x * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
  let z : ℂ := (((x * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)
  let w : ℂ := (θ : ℂ) * Complex.I
  have hpred : (((x * Real.sin θ - ((n - 1 : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
      z + w := by
    dsimp [z, w]
    push_cast
    ring
  have hsucc : (((x * Real.sin θ - ((n + 1 : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) =
      z - w := by
    dsimp [z, w]
    push_cast
    ring
  have hw : Complex.exp w - Complex.exp (-w) =
      2 * ((Real.sin θ : ℂ) * Complex.I) := by
    dsimp [w]
    rw [Complex.exp_mul_I]
    have hneg : -((θ : ℂ) * Complex.I) = (-(θ : ℂ)) * Complex.I := by ring
    rw [hneg, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
      Complex.ofReal_sin]
    ring
  rw [hpred, hsucc, Complex.exp_add, Complex.exp_sub]
  have hne : Complex.exp w ≠ 0 := Complex.exp_ne_zero _
  rw [show Complex.exp z / Complex.exp w = Complex.exp z * Complex.exp (-w) by
    rw [Complex.exp_neg]; field_simp]
  calc
    Complex.exp z * Complex.exp w - Complex.exp z * Complex.exp (-w) =
        Complex.exp z * (Complex.exp w - Complex.exp (-w)) := by ring
    _ = 2 * ((Real.sin θ : ℂ) * Complex.I) * Complex.exp z := by rw [hw]; ring

/-- Complex form of `2 J_n' = J_{n-1} - J_{n+1}`. -/
theorem besselPrimeZC_eq_pred_sub_succ (n : ℤ) (x : ℝ) :
    besselPrimeZC n x =
      (((besselJZ (n - 1) x - besselJZ (n + 1) x : ℝ) : ℂ)) / 2 := by
  have hm := besselJZ_eq_two_pi_integral (n - 1) x
  have hp := besselJZ_eq_two_pi_integral (n + 1) x
  have hInt :
      (∫ θ in 0..2 * Real.pi, (Real.sin θ : ℂ) * Complex.I *
        Complex.exp (((x * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)) =
      (2 * (Real.pi : ℂ)) *
        (((besselJZ (n - 1) x - besselJZ (n + 1) x : ℝ) : ℂ)) / 2 := by
    calc
      (∫ θ in 0..2 * Real.pi, (Real.sin θ : ℂ) * Complex.I *
          Complex.exp (((x * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)) =
          (∫ θ in 0..2 * Real.pi,
            (Complex.exp (((x * Real.sin θ - ((n - 1 : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) -
             Complex.exp (((x * Real.sin θ - ((n + 1 : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)) / 2) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        dsimp only
        rw [exp_besselPhase_pred_sub_succ]
        ring
      _ = ((∫ θ in 0..2 * Real.pi,
            Complex.exp (((x * Real.sin θ - ((n - 1 : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)) -
          (∫ θ in 0..2 * Real.pi,
            Complex.exp (((x * Real.sin θ - ((n + 1 : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I))) / 2 := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
          ((by fun_prop : Continuous (fun θ : ℝ =>
            Complex.exp (((x * Real.sin θ - ((n - 1 : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I))).intervalIntegrable _ _)
          ((by fun_prop : Continuous (fun θ : ℝ =>
            Complex.exp (((x * Real.sin θ - ((n + 1 : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I))).intervalIntegrable _ _)]
      _ = (2 * (Real.pi : ℂ)) *
          (((besselJZ (n - 1) x - besselJZ (n + 1) x : ℝ) : ℂ)) / 2 := by
        rw [hm, hp]
        push_cast
        ring
  unfold besselPrimeZC
  rw [hInt]
  field_simp [Real.pi_ne_zero]

/-- The actual real Bessel derivative satisfies the classical three-term
derivative recurrence. -/
theorem besselPrimeZ_eq_pred_sub_succ (n : ℤ) (x : ℝ) :
    besselPrimeZ n x = (besselJZ (n - 1) x - besselJZ (n + 1) x) / 2 := by
  have h := congrArg Complex.re (besselPrimeZC_eq_pred_sub_succ n x)
  simpa [besselPrimeZ] using h

end LargestTypicalDegrees
