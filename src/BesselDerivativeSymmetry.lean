/-
Reflection symmetry of the integer-order Bessel derivative.
-/
import BesselDerivative

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

lemma besselPrimeZ_neg_natCast (n : ℕ) (x : ℝ) :
    besselPrimeZ (-(n : ℤ)) x = (-1 : ℝ) ^ n * besselPrimeZ (n : ℤ) x := by
  have h₁ := hasDerivAt_besselJZ (-(n : ℤ)) x
  have h₂ := (hasDerivAt_besselJZ (n : ℤ) x).const_mul ((-1 : ℝ) ^ n)
  have hfun : (fun y : ℝ => besselJZ (-(n : ℤ)) y) =
      (fun y : ℝ => (-1 : ℝ) ^ n * besselJZ (n : ℤ) y) := by
    funext y
    exact besselJZ_neg_natCast n y
  change HasDerivAt (fun y : ℝ => besselJZ (-(n : ℤ)) y)
    (besselPrimeZ (-(n : ℤ)) x) x at h₁
  rw [hfun] at h₁
  exact h₁.unique h₂

lemma norm_besselPrimeZ_neg_natCast (n : ℕ) (x : ℝ) :
    ‖besselPrimeZ (-(n : ℤ)) x‖ = ‖besselPrimeZ (n : ℤ) x‖ := by
  rw [besselPrimeZ_neg_natCast, norm_mul]
  simp

/-- Reflection preserves the norm of the actual Bessel derivative. -/
theorem norm_besselPrimeZ_neg (i : ℤ) (x : ℝ) :
    ‖besselPrimeZ (-i) x‖ = ‖besselPrimeZ i x‖ := by
  cases i with
  | ofNat n =>
      exact norm_besselPrimeZ_neg_natCast n x
  | negSucc n =>
      have h := norm_besselPrimeZ_neg_natCast (n + 1) x
      have he : -((n + 1 : ℕ) : ℤ) = Int.negSucc n := by omega
      rw [he] at h
      have hp : -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) := by omega
      rw [hp]
      exact h.symm

end LargestTypicalDegrees
