import Mathlib

/-!
# Elementary factorial bounds

The proofs use finite products and the exponential series, not Stirling's
formula.  The final estimate is the uniform lower bound for descending
factorials used in the symmetric-group conjugacy-class estimate.
-/

namespace LargestTypicalDegrees

open scoped BigOperators Nat
open Finset

/-- The factorial product with the factors in decreasing order. -/
theorem factorial_eq_prod_range_sub (s : ℕ) :
    s ! = ∏ i ∈ range s, (s - i) := by
  rw [Nat.factorial_eq_prod_range_add_one]
  rw [← Finset.prod_range_reflect (fun i => i + 1) s]
  apply Finset.prod_congr rfl
  intro i hi
  have his : i < s := Finset.mem_range.mp hi
  omega

/-- The exponential-series bound `s^s / s! ≤ exp s`, rearranged as
`(s / e)^s ≤ s!`. -/
theorem pow_div_exp_le_factorial (s : ℕ) :
    ((s : ℝ) / Real.exp 1) ^ s ≤ (s ! : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (s : ℝ) (Nat.cast_nonneg s) s
  have hf : (0 : ℝ) < (s ! : ℝ) := by exact_mod_cast s.factorial_pos
  have he : (0 : ℝ) < Real.exp (s : ℝ) := Real.exp_pos _
  have h' : (s : ℝ) ^ s / Real.exp (s : ℝ) ≤ (s ! : ℝ) := by
    apply (div_le_iff₀ he).2
    have hm := (div_le_iff₀ hf).1 h
    nlinarith
  have hexp : Real.exp (s : ℝ) = Real.exp 1 ^ s := by
    simp
  rw [hexp] at h'
  rw [div_pow]
  exact h'

/-- The product form of `(n / s)^s s! ≤ (n)_s`, for `1 ≤ s ≤ n`.
Each factor in the reversed product obeys `n(s-i)/s ≤ n-i`. -/
theorem pow_div_mul_factorial_le_descFactorial {n s : ℕ} (hs : 0 < s) (hsn : s ≤ n) :
    ((n : ℝ) / s) ^ s * (s ! : ℝ) ≤ (n.descFactorial s : ℝ) := by
  have hfac : (s ! : ℝ) = ∏ i ∈ range s, ((s - i : ℕ) : ℝ) := by
    rw [← Nat.cast_prod, ← factorial_eq_prod_range_sub]
  have hdesc : (n.descFactorial s : ℝ) =
      ∏ i ∈ range s, ((n - i : ℕ) : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hfactor (i : ℕ) (hi : i ∈ range s) :
      ((n : ℝ) / s) * ((s - i : ℕ) : ℝ) ≤ ((n - i : ℕ) : ℝ) := by
    have his : i < s := Finset.mem_range.mp hi
    have hin : i ≤ n := his.le.trans hsn
    rw [Nat.cast_sub his.le, Nat.cast_sub hin]
    have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hnns : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
    have hipos : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    rw [div_mul_eq_mul_div, div_le_iff₀ hspos]
    nlinarith [mul_nonneg hipos (sub_nonneg.mpr hnns)]
  have hprod := Finset.prod_le_prod
    (fun i _ => mul_nonneg (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg s))
      (Nat.cast_nonneg (s - i))) (fun i hi => hfactor i hi)
  rw [hdesc]
  calc
    ((n : ℝ) / s) ^ s * (s ! : ℝ) =
        (∏ _i ∈ range s, ((n : ℝ) / s)) * ∏ i ∈ range s, ((s - i : ℕ) : ℝ) := by
      rw [hfac, Finset.prod_const, Finset.card_range]
    _ = ∏ i ∈ range s, (((n : ℝ) / s) * ((s - i : ℕ) : ℝ)) :=
      Finset.prod_mul_distrib.symm
    _ ≤ _ := hprod

/-- The standard binomial lower bound `choose n s ≥ (n / s)^s`. -/
theorem pow_div_le_choose {n s : ℕ} (hs : 0 < s) (hsn : s ≤ n) :
    ((n : ℝ) / s) ^ s ≤ (n.choose s : ℝ) := by
  have h := pow_div_mul_factorial_le_descFactorial hs hsn
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have hf : (0 : ℝ) < (s ! : ℝ) := by exact_mod_cast s.factorial_pos
  apply le_of_mul_le_mul_right (a := (s ! : ℝ)) _ hf
  calc
    ((n : ℝ) / s) ^ s * (s ! : ℝ) ≤ (s ! : ℝ) * (n.choose s : ℝ) := by
      exact_mod_cast h
    _ = (n.choose s : ℝ) * (s ! : ℝ) := mul_comm _ _

/-- Uniform descending-factorial lower bound `(n / e)^s ≤ (n)_s`. -/
theorem pow_div_exp_le_descFactorial {n s : ℕ} (hs : 0 < s) (hsn : s ≤ n) :
    ((n : ℝ) / Real.exp 1) ^ s ≤ (n.descFactorial s : ℝ) := by
  have hc := pow_div_le_choose hs hsn
  have hf := pow_div_exp_le_factorial s
  have hmul := mul_le_mul hf hc
    (pow_nonneg (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg s)) s)
    (Nat.cast_nonneg (s !))
  calc
    ((n : ℝ) / Real.exp 1) ^ s =
        ((s : ℝ) / Real.exp 1) ^ s * ((n : ℝ) / s) ^ s := by
      rw [← mul_pow]
      have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
      congr 1
      field_simp
    _ ≤ (s ! : ℝ) * (n.choose s : ℝ) := hmul
    _ = (n.descFactorial s : ℝ) := by
      rw [← Nat.cast_mul, Nat.descFactorial_eq_factorial_mul_choose]

end LargestTypicalDegrees
