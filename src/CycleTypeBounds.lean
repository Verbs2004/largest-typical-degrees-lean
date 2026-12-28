import Mathlib
import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-!
# Elementary cycle-type and partition bounds
-/

namespace LargestTypicalDegrees

open scoped BigOperators Nat
open Finset

/-- A multiset all of whose parts are at least two has at most `sum / 2` parts. -/
theorem two_mul_card_le_sum (τ : Multiset ℕ) (hτ : ∀ a ∈ τ, 2 ≤ a) :
    2 * τ.card ≤ τ.sum := by
  induction τ using Multiset.induction with
  | empty => simp
  | cons a τ ih =>
    have ha : 2 ≤ a := hτ a (Multiset.mem_cons_self a τ)
    have htail : ∀ b ∈ τ, 2 ≤ b := by
      intro b hb
      exact hτ b (Multiset.mem_cons_of_mem hb)
    have hi := ih htail
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

/-- Product of the parts is at most `2` raised to their sum. -/
theorem multiset_prod_le_two_pow_sum (τ : Multiset ℕ) : τ.prod ≤ 2 ^ τ.sum := by
  induction τ using Multiset.induction with
  | empty => simp
  | cons a τ ih =>
    have ha : a ≤ 2 ^ a := a.lt_two_pow_self.le
    calc
      (a ::ₘ τ).prod = a * τ.prod := Multiset.prod_cons a τ
      _ ≤ 2 ^ a * 2 ^ τ.sum := Nat.mul_le_mul ha ih
      _ = 2 ^ (a ::ₘ τ).sum := by rw [Multiset.sum_cons, pow_add]

/-- The factorials of multiplicities divide, and hence are bounded by, the
factorial of the multiset cardinality. -/
theorem prod_count_factorial_le_factorial_card (τ : Multiset ℕ) :
    (∏ n ∈ τ.toFinset, (τ.count n)!) ≤ (τ.card)! := by
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  have h := Nat.prod_factorial_dvd_factorial_sum τ.toFinset (fun n => τ.count n)
  rw [Multiset.toFinset_sum_count_eq] at h
  exact h

/-- Multiplicity-factorial bound in terms of the sum of a cycle type. -/
theorem prod_count_factorial_le_factorial_half_sum (τ : Multiset ℕ)
    (hτ : ∀ a ∈ τ, 2 ≤ a) :
    (∏ n ∈ τ.toFinset, (τ.count n)!) ≤ (τ.sum / 2)! := by
  calc
    _ ≤ (τ.card)! := prod_count_factorial_le_factorial_card τ
    _ ≤ (τ.sum / 2)! := by
      apply Nat.factorial_le
      have h := two_mul_card_le_sum τ hτ
      omega

/-- A deliberately simple upper bound for the non-fixed-point factor of a
permutation centralizer.  The constants are weaker than those in the paper but
sufficient for a quadratic inverse-`n` tail. -/
theorem cycleCentralizer_le (τ : Multiset ℕ) (hτ : ∀ a ∈ τ, 2 ≤ a) :
    τ.prod * (∏ n ∈ τ.toFinset, (τ.count n)!) ≤
      2 ^ τ.sum * (τ.sum / 2) ^ (τ.sum / 2) := by
  calc
    _ ≤ 2 ^ τ.sum * (τ.sum / 2)! :=
      Nat.mul_le_mul (multiset_prod_le_two_pow_sum τ)
        (prod_count_factorial_le_factorial_half_sum τ hτ)
    _ ≤ 2 ^ τ.sum * (τ.sum / 2) ^ (τ.sum / 2) := by
      apply Nat.mul_le_mul_left
      exact Nat.factorial_le_pow _

/-- There are at most `2^n` partitions of `n`, via surjection from compositions. -/
theorem card_partition_le_two_pow (n : ℕ) : Fintype.card n.Partition ≤ 2 ^ n := by
  calc
    Fintype.card n.Partition ≤ Fintype.card (Composition n) :=
      Fintype.card_le_of_surjective (Nat.Partition.ofComposition n)
        Nat.Partition.ofComposition_surj
    _ = 2 ^ (n - 1) := composition_card n
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

/-- A natural power with half the exponent is bounded by the full power of the
square root. -/
theorem pow_half_le_sqrt_pow {x : ℝ} (hx : 1 ≤ x) (s : ℕ) :
    x ^ (s / 2) ≤ (Real.sqrt x) ^ s := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hs : 1 ≤ (Real.sqrt x) ^ (s % 2) :=
    one_le_pow₀ (Real.one_le_sqrt.mpr hx)
  calc
    x ^ (s / 2) ≤ x ^ (s / 2) * (Real.sqrt x) ^ (s % 2) :=
      le_mul_of_one_le_right (pow_nonneg hx0 _) hs
    _ = (Real.sqrt x) ^ s := by
      conv_rhs => rw [show s = 2 * (s / 2) + s % 2 by omega]
      rw [pow_add, pow_mul, Real.sq_sqrt hx0]

end LargestTypicalDegrees
