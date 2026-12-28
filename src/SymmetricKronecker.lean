import SymmetricClassTail
import KroneckerConsequences

/-!
# Kronecker variance and total variation on symmetric groups
-/

namespace LargestTypicalDegrees

open scoped BigOperators Nat Classical
open Finset

namespace RealCharacterTable

variable {n : ℕ} (T : RealCharacterTable (Sym n))

/-- The centered Kronecker second moment has an explicit quadratic upper bound. -/
theorem ratioCenteredSqExpectation_le_quadratic
    (hn4 : 4 ≤ n) (hn : 64 * Real.exp 1 ^ 2 ≤ (n : ℝ)) :
    T.ratioCenteredSqExpectation ≤ classTailConstant / (n : ℝ) ^ 2 := by
  let _ : DecidableEq (Sym n) := fun a b => Classical.propDecidable (a = b)
  rw [T.ratioCenteredSqExpectation_eq_nonidentity_class_sum]
  exact nonidentity_class_sum_le_quadratic (n := n) hn4 hn

theorem secondMoment_eq_one_add_centered :
    T.secondMoment = 1 + T.ratioCenteredSqExpectation := by
  rw [T.ratioCenteredSqExpectation_eq_secondMoment_sub_one]
  ring

theorem kroneckerAlpha_le_one : T.kroneckerAlpha ≤ 1 := by
  exact inv_le_one_of_one_le₀ T.one_le_secondMoment

theorem abs_kroneckerAlpha_sub_one_le :
    |T.kroneckerAlpha - 1| ≤ T.ratioCenteredSqExpectation := by
  have hv : 0 ≤ T.ratioCenteredSqExpectation := T.ratioCenteredSqExpectation_nonneg
  have hsub : 1 - T.kroneckerAlpha =
      T.ratioCenteredSqExpectation * T.kroneckerAlpha := by
    unfold kroneckerAlpha
    rw [T.secondMoment_eq_one_add_centered]
    (field_simp [ne_of_gt T.secondMoment_pos]; ring)
  rw [abs_of_nonpos (sub_nonpos.mpr T.kroneckerAlpha_le_one), neg_sub, hsub]
  exact mul_le_of_le_one_right hv T.kroneckerAlpha_le_one

/-- A simple total-variation bound in terms of the centered second moment. -/
theorem kroneckerTV_le_centered_add_sqrt :
    T.kroneckerTV ≤ T.ratioCenteredSqExpectation +
      Real.sqrt T.ratioCenteredSqExpectation := by
  have hv : 0 ≤ T.ratioCenteredSqExpectation := T.ratioCenteredSqExpectation_nonneg
  have hsecond : T.secondMoment - 1 = T.ratioCenteredSqExpectation := by
    rw [T.secondMoment_eq_one_add_centered]
    ring
  have h := T.kroneckerTV_le_sqrt
  rw [hsecond] at h
  have hα := T.abs_kroneckerAlpha_sub_one_le
  calc
    T.kroneckerTV ≤ T.kroneckerAlpha / 2 *
        (T.ratioCenteredSqExpectation +
          2 * Real.sqrt T.ratioCenteredSqExpectation) +
        (1 / 2 : ℝ) * |T.kroneckerAlpha - 1| := h
    _ ≤ (1 / 2 : ℝ) * (T.ratioCenteredSqExpectation +
          2 * Real.sqrt T.ratioCenteredSqExpectation) +
        (1 / 2 : ℝ) * T.ratioCenteredSqExpectation := by
      apply add_le_add
      · have hhalf : T.kroneckerAlpha / 2 ≤ 1 / 2 :=
          div_le_div_of_nonneg_right T.kroneckerAlpha_le_one (by norm_num)
        exact mul_le_mul_of_nonneg_right hhalf (by positivity)
      · exact mul_le_mul_of_nonneg_left hα (by norm_num)
    _ = T.ratioCenteredSqExpectation + Real.sqrt T.ratioCenteredSqExpectation := by
      ring

@[simp] theorem classTailConstant_pos : 0 < classTailConstant := by
  unfold classTailConstant
  positivity

/-- Explicit total-variation bound of order `n⁻¹`. -/
theorem kroneckerTV_le_quadratic
    (hn4 : 4 ≤ n) (hn : 64 * Real.exp 1 ^ 2 ≤ (n : ℝ)) :
    T.kroneckerTV ≤ classTailConstant / (n : ℝ) ^ 2 +
      Real.sqrt classTailConstant / n := by
  have hnpos : (0 : ℝ) < n := by
    have he : 0 < 64 * Real.exp 1 ^ 2 := by positivity
    linarith
  have hv := T.ratioCenteredSqExpectation_le_quadratic hn4 hn
  have hmain := T.kroneckerTV_le_centered_add_sqrt
  have hsqrt : Real.sqrt T.ratioCenteredSqExpectation ≤
      Real.sqrt classTailConstant / n := by
    calc
      Real.sqrt T.ratioCenteredSqExpectation ≤
          Real.sqrt (classTailConstant / (n : ℝ) ^ 2) := Real.sqrt_le_sqrt hv
      _ = Real.sqrt classTailConstant / Real.sqrt ((n : ℝ) ^ 2) :=
        Real.sqrt_div classTailConstant_pos.le _
      _ = Real.sqrt classTailConstant / n := by
        rw [Real.sqrt_sq (Nat.cast_nonneg n)]
  have hC : 0 ≤ classTailConstant / (n : ℝ) ^ 2 :=
    div_nonneg classTailConstant_pos.le (sq_nonneg _)
  nlinarith

end RealCharacterTable

end LargestTypicalDegrees
