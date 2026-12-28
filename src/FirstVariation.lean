/- Analytic rounding-error estimates for the discrete first variation. -/
import ContinuumPotential

open scoped BigOperators Topology Real
open Finset Filter intervalIntegral

namespace LargestTypicalDegrees

/-- Second-order logarithm remainder, after restoring its linear term. -/
theorem abs_log_sub_log_add_div_le_two_div_sq {y δ : ℝ}
    (hy : 2 < |y|) (hδ : |δ| < 1) :
    |Real.log |y - δ| - Real.log |y| + δ / y| ≤ 2 / y ^ 2 := by
  have hy0 : y ≠ 0 := by
    intro h
    subst y
    norm_num at hy
  have hypos : 0 < y ^ 2 := sq_pos_of_ne_zero hy0
  have hu : |δ / y| < 1 := by
    rw [abs_div]
    exact (div_lt_one (by positivity)).2 (hδ.trans (by linarith))
  have huHalf : |δ / y| < 1 / 2 := by
    rw [abs_div]
    apply (div_lt_iff₀ (by positivity)).2
    have hy' : 0 < |y| := by positivity
    nlinarith
  have hu1 : 1 - δ / y ≠ 0 := by
    have h := (abs_lt.mp hu).2
    linarith
  have hfactor : |y - δ| = |y| * |1 - δ / y| := by
    rw [← abs_mul]
    congr 1
    field_simp [hy0]
  have hremainder := Real.abs_log_sub_add_sum_range_le (x := δ / y) hu 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at hremainder
  have hmain : |Real.log |y - δ| - Real.log |y| + δ / y| ≤
      |δ / y| ^ 2 / (1 - |δ / y|) := by
    rw [hfactor, Real.log_mul (abs_ne_zero.mpr hy0) (abs_ne_zero.mpr hu1),
      Real.log_abs, Real.log_abs]
    convert hremainder using 1
    ring_nf
  calc
    _ ≤ |δ / y| ^ 2 / (1 - |δ / y|) := hmain
    _ ≤ 2 * |δ / y| ^ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - |δ / y|)]
      nlinarith [sq_nonneg |δ / y|]
    _ ≤ 2 * (1 / y ^ 2) := by
      have hsq : |δ / y| ^ 2 ≤ 1 / y ^ 2 := by
        rw [abs_div, div_pow]
        simp only [sq_abs]
        apply (div_le_div_iff_of_pos_right hypos).2
        exact (sq_le_one_iff_abs_le_one δ).2 hδ.le
      linarith
    _ = 2 / y ^ 2 := by ring

/-- A finite mean-zero rounding average has an inverse-square far-field error. -/
theorem abs_weighted_log_roundingError_le_two_div_sq {ι : Type*}
    (s : Finset ι) (w δ : ι → ℝ) (y : ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1)
    (hmean : ∑ k ∈ s, w k * δ k = 0)
    (hy : 2 < |y|) (hδ : ∀ k ∈ s, |δ k| < 1) :
    |∑ k ∈ s, w k * (Real.log |y - δ k| - Real.log |y|)| ≤ 2 / y ^ 2 := by
  have hlin : ∑ k ∈ s, w k * (δ k / y) = 0 := by
    calc
      _ = (∑ k ∈ s, w k * δ k) / y := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = 0 := by rw [hmean, zero_div]
  have hrepr : (∑ k ∈ s, w k * (Real.log |y - δ k| - Real.log |y|)) =
      ∑ k ∈ s, w k * (Real.log |y - δ k| - Real.log |y| + δ k / y) := by
    calc
      _ = (∑ k ∈ s, w k * (Real.log |y - δ k| - Real.log |y| + δ k / y)) -
          ∑ k ∈ s, w k * (δ k / y) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by rw [hlin, sub_zero]
  rw [hrepr]
  calc
    _ ≤ ∑ k ∈ s, |w k * (Real.log |y - δ k| - Real.log |y| + δ k / y)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ s, w k * |Real.log |y - δ k| - Real.log |y| + δ k / y| := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [abs_mul, abs_of_nonneg (hw k hk)]
    _ ≤ ∑ k ∈ s, w k * (2 / y ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left
        (abs_log_sub_log_add_div_le_two_div_sq hy (hδ k hk)) (hw k hk)
    _ = 2 / y ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]

end LargestTypicalDegrees
