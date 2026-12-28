import ArcsineLinearCoefficient
import HHalfPairing

/-!
# Pairing the actual arcsine coefficient with a cumulative discrepancy

The final bounds in this file are obtained from the accepted global
`H^(1/2)` pairing theorem and the coefficient-specific variation/support
estimate.  No bounded-height wrapper is substituted for the general pairing.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- **Actual arcsine linear-discrepancy pairing.**  The left side is the raw
paper coefficient on its cutoff interval; the right side uses its proved
`O(J log² N)` energy bound. -/
theorem abs_arcsineLinearCoefficient_mul_shift_le
    {t : ℝ} (ht : 0 < t) {J N : ℕ} (hJ : 1 ≤ J) (hN : 1 ≤ N) (hJN : J ≤ N)
    (s : Finset ℤ) (u : ℤ → ℝ) (hu : ∀ j ∉ s, u j = 0) :
    |∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      arcsineLinearCoefficient t J n * (u (n + 1) - u n)| ≤
      (2 / Real.pi) * √(384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) *
        √(hHalfEnergy u) := by
  let b : ℤ → ℝ := arcsineLinearCoefficientCutoff t J (-(N : ℤ)) (N : ℤ)
  have hb : ∀ j ∉ Finset.Icc (-(N : ℤ)) (N : ℤ), b j = 0 :=
    fun j hj => arcsineLinearCoefficientCutoff_eq_zero_of_notMem t J _ _ hj
  have H := abs_sum_mul_shift_le_two_div_pi (Finset.Icc (-(N : ℤ)) (N : ℤ)) b hb s u hu
  have hleft : (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      arcsineLinearCoefficient t J n * (u (n + 1) - u n)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), b n * (u (n + 1) - u n) := by
    apply Finset.sum_congr rfl
    intro n hn
    dsimp [b, arcsineLinearCoefficientCutoff]
    rw [if_pos hn]
  rw [hleft]
  calc
    _ ≤ (2 / Real.pi) * √(hHalfEnergy b) * √(hHalfEnergy u) := H
    _ ≤ (2 / Real.pi) * √(384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) *
        √(hHalfEnergy u) := by
      have hE := hHalfEnergy_arcsineLinearCoefficientCutoff_symmetric_le ht hJ hN hJN
      have hpi : 0 ≤ 2 / Real.pi := by positivity
      have hsqrt : √(hHalfEnergy b) ≤
          √(384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hE
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsqrt hpi) (Real.sqrt_nonneg _)

/-- **Bounded-height linear-discrepancy estimate.**  This is the separate
`O(J)` case for the rounding partition, proved by Abel summation and the
actual coefficient variation rather than by the square-root pairing. -/
theorem abs_sum_range_arcsineLinearCoefficient_mul_shift_le
    {t : ℝ} (ht : 0 < t) (J : ℕ) (L : ℤ) (n : ℕ)
    (U : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hU0 : U 0 = 0) (hUn : U n = 0) (hU : ∀ i, |U i| ≤ B) :
    |∑ r ∈ Finset.range n, arcsineLinearCoefficient t J (L + (r : ℤ)) *
      (U (r + 1) - U r)| ≤ 8 * B * (J : ℝ) := by
  let b : ℕ → ℝ := fun r => arcsineLinearCoefficient t J (L + (r : ℤ))
  have hAbel := abs_sum_range_mul_sub_le b U n B hU0 hUn hU
  have hv := sum_range_abs_arcsineLinearCoefficient_step_le ht J L (n - 1)
  change |∑ r ∈ Finset.range n, b r * (U (r + 1) - U r)| ≤ _
  calc
    _ ≤ B * ∑ r ∈ Finset.range (n - 1), |b (r + 1) - b r| := hAbel
    _ ≤ B * (8 * (J : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      simpa only [b, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast,
        add_assoc] using hv
    _ = 8 * B * (J : ℝ) := by ring

/-- A supplied cumulative-discrepancy energy bound can be inserted directly,
yielding the `sqrt(J * E) * log N` scale used in the global argument. -/
theorem abs_arcsineLinearCoefficient_mul_shift_le_of_energy
    {t : ℝ} (ht : 0 < t) {J N : ℕ} (hJ : 1 ≤ J) (hN : 1 ≤ N) (hJN : J ≤ N)
    (s : Finset ℤ) (u : ℤ → ℝ) (hu : ∀ j ∉ s, u j = 0)
    {E : ℝ} (hE0 : 0 ≤ E) (hEu : hHalfEnergy u ≤ E) :
    |∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      arcsineLinearCoefficient t J n * (u (n + 1) - u n)| ≤
      (2 / Real.pi) * √(384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) * √E := by
  calc
    _ ≤ (2 / Real.pi) * √(384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) *
        √(hHalfEnergy u) :=
      abs_arcsineLinearCoefficient_mul_shift_le ht hJ hN hJN s u hu
    _ ≤ _ := by
      have hsqrt : √(hHalfEnergy u) ≤ √E := Real.sqrt_le_sqrt hEu
      exact mul_le_mul_of_nonneg_left hsqrt (by positivity)

end LargestTypicalDegrees
