/-
Exact BOO-kernel formula in terms of Bessel values and derivatives.
-/
import BesselDerivativeRecurrence

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- The successor recurrence obtained by eliminating `J_{i-1}` between the
three-term recurrence and the derivative recurrence. -/
theorem besselJZ_succ_eq_order_mul_sub_prime (i : ℤ) {t : ℝ} (ht : t ≠ 0) :
    besselJZ (i + 1) (2 * t) =
      (i : ℝ) / (2 * t) * besselJZ i (2 * t) - besselPrimeZ i (2 * t) := by
  have h₃ := besselJZ_threeTermRecurrence (2 * t) i
  have hp := besselPrimeZ_eq_pred_sub_succ i (2 * t)
  have h₁ : i + 1 - 1 = i := by ring
  have h₂ : i + 1 + 1 = i + 2 := by ring
  field_simp [ht]
  linear_combination (2 * t) * hp - h₃ / 2

/-- Off-diagonal BOO kernel as a diagonal term plus the two weighted
crossing terms from the paper. -/
theorem besselProjection_eq_prime {i j : ℤ} (hij : i ≠ j) {t : ℝ} (ht : t ≠ 0) :
    besselProjection i j t =
      -(1 / 2 : ℝ) * besselJZ i (2 * t) * besselJZ j (2 * t) +
        t * (besselPrimeZ i (2 * t) * besselJZ j (2 * t) -
          besselJZ i (2 * t) * besselPrimeZ j (2 * t)) / ((i : ℝ) - (j : ℝ)) := by
  have hr : (i : ℝ) - (j : ℝ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast hij)
  have h := besselProjection_eq_offDiag hij t
  rw [besselJZ_succ_eq_order_mul_sub_prime j ht,
    besselJZ_succ_eq_order_mul_sub_prime i ht] at h
  rw [h]
  field_simp [hr, ht]
  ring

end LargestTypicalDegrees
