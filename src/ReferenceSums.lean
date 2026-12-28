/- Exact finite sums used in the reference-energy Euler--Maclaurin step. -/
import Mathlib

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees

/-- The additive logarithm of `d!`, written as a sum over `1,…,d`. -/
noncomputable def factorialLogSum (d : ℕ) : ℝ :=
  ∑ h ∈ Icc 1 d, Real.log (h : ℝ)

@[simp] theorem factorialLogSum_zero : factorialLogSum 0 = 0 := by
  simp [factorialLogSum]

theorem factorialLogSum_succ (d : ℕ) :
    factorialLogSum (d + 1) = factorialLogSum d + Real.log (d + 1 : ℕ) := by
  have hset : Icc 1 (d + 1) = insert (d + 1) (Icc 1 d) := by
    ext h
    simp only [mem_Icc, mem_insert]
    omega
  have hnot : d + 1 ∉ Icc 1 d := by simp
  unfold factorialLogSum
  rw [hset, sum_insert hnot]
  ring

/-- `factorialLogSum` is exactly the real logarithm of the factorial. -/
theorem factorialLogSum_eq_log_factorial (d : ℕ) :
    factorialLogSum d = Real.log (d.factorial : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [factorialLogSum_succ, ih, Nat.factorial_succ]
      push_cast
      rw [Real.log_mul]
      · ring
      · positivity
      · exact_mod_cast (Nat.factorial_ne_zero d)

/-- Exact separation of the linear and weighted logarithmic sums in the
reference-energy tent sum. -/
theorem tentLogSum_eq_factorial_sub (d : ℕ) :
    (∑ h ∈ Icc 1 (d - 1), ((d : ℝ) - (h : ℝ)) * Real.log (h : ℝ)) =
      (d : ℝ) * factorialLogSum (d - 1) -
        ∑ h ∈ Icc 1 (d - 1), (h : ℝ) * Real.log (h : ℝ) := by
  unfold factorialLogSum
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro h hh
  ring

/-- The same tent sum with the factorial written explicitly. -/
theorem tentLogSum_eq_log_factorial_sub (d : ℕ) :
    (∑ h ∈ Icc 1 (d - 1), ((d : ℝ) - (h : ℝ)) * Real.log (h : ℝ)) =
      (d : ℝ) * Real.log ((d - 1).factorial : ℝ) -
        ∑ h ∈ Icc 1 (d - 1), (h : ℝ) * Real.log (h : ℝ) := by
  rw [tentLogSum_eq_factorial_sub, factorialLogSum_eq_log_factorial]

end LargestTypicalDegrees
