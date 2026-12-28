import KroneckerConsequences

/-!
# Maximal Kronecker coefficients

This file turns the pointwise Pak--Panova--Yeliussizov bounds for a real
character table into bounds for the actual maxima over all indices and triples.
It also gives the exact logarithmic error comparison used in Section 6 of the
paper.  No asymptotic or representation-theoretic input is assumed.
-/

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

namespace RealCharacterTable

variable {G : Type*} [Group G] [Fintype G]
variable (T : RealCharacterTable G)

local instance instFintypeIndexMaximalKronecker : Fintype T.Index := T.fintypeIndex

/-- The largest degree in a real character table (zero for an empty index). -/
noncomputable def maxDegree : ℕ := Finset.univ.sup T.degree

/-- The largest Kronecker coefficient in a real character table. -/
noncomputable def maxCoeff : ℕ :=
  Finset.univ.sup (fun x : T.Triple => T.coeff x.1 x.2.1 x.2.2)

theorem degree_le_maxDegree (a : T.Index) : T.degree a ≤ T.maxDegree := by
  exact Finset.le_sup (Finset.mem_univ a)

theorem coeff_le_maxCoeff (a b c : T.Index) : T.coeff a b c ≤ T.maxCoeff := by
  exact Finset.le_sup (f := fun x : T.Triple => T.coeff x.1 x.2.1 x.2.2)
    (Finset.mem_univ (a, b, c))

/-- Every Kronecker coefficient is at most the largest character degree. -/
theorem coeff_le_maxDegree (a b c : T.Index) : T.coeff a b c ≤ T.maxDegree := by
  have h : (T.coeff a b c : ℝ) ≤ (T.maxDegree : ℝ) := by
    calc
      (T.coeff a b c : ℝ) ≤ T.degree a := by
        exact (T.coeff_le_min_degree a b c).trans
          (min_le_left _ _ |>.trans (min_le_left _ _))
      _ ≤ T.maxDegree := by exact_mod_cast T.degree_le_maxDegree a
  exact_mod_cast h

/-- The global maximal Kronecker coefficient is at most the global maximal
character degree. -/
theorem maxCoeff_le_maxDegree : T.maxCoeff ≤ T.maxDegree := by
  apply Finset.sup_le
  intro x _
  exact T.coeff_le_maxDegree x.1 x.2.1 x.2.2

section Nonempty

variable [Nonempty T.Index]

/-- A largest degree is attained. -/
theorem exists_degree_eq_maxDegree : ∃ a : T.Index, T.degree a = T.maxDegree := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ
    (Finset.univ_nonempty : (Finset.univ : Finset T.Index).Nonempty) T.degree
  exact ⟨a, ha.symm⟩

/-- A largest Kronecker coefficient is attained. -/
theorem exists_triple_eq_maxCoeff :
    ∃ x : T.Triple, T.coeff x.1 x.2.1 x.2.2 = T.maxCoeff := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ
    (Finset.univ_nonempty : (Finset.univ : Finset T.Triple).Nonempty)
    (fun x : T.Triple => T.coeff x.1 x.2.1 x.2.2)
  exact ⟨x, hx.symm⟩

@[simp] theorem maxDegree_pos : 0 < T.maxDegree := by
  obtain ⟨a, ha⟩ := T.exists_degree_eq_maxDegree
  rw [← ha]
  exact T.degree_pos a

/-- The diagonal lower bound at a degree maximizer, with the global maximum
of the Kronecker coefficients on the right. -/
theorem maxDegree_fourth_le_card_mul_card_mul_maxCoeff_sq :
    (T.maxDegree : ℝ) ^ 4 ≤
      ((Fintype.card T.Index : ℝ) * (Nat.card G : ℝ)) * (T.maxCoeff : ℝ) ^ 2 := by
  obtain ⟨a, ha⟩ := T.exists_degree_eq_maxDegree
  obtain ⟨c, hc⟩ := T.exists_diagonal_lower_bound a
  have hcK_nat : T.coeff a a c ≤ T.maxCoeff := T.coeff_le_maxCoeff a a c
  have hcK : (T.coeff a a c : ℝ) ^ 2 ≤ (T.maxCoeff : ℝ) ^ 2 := by
    have hcast : (T.coeff a a c : ℝ) ≤ (T.maxCoeff : ℝ) := by exact_mod_cast hcK_nat
    have hc0 : (0 : ℝ) ≤ (T.coeff a a c : ℝ) := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) ≤ (T.maxCoeff : ℝ) := Nat.cast_nonneg _
    nlinarith
  rw [ha] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left hcK (by positivity))

@[simp] theorem maxCoeff_pos : 0 < T.maxCoeff := by
  by_contra h
  have hzero : T.maxCoeff = 0 := Nat.eq_zero_of_not_pos h
  have hmain := T.maxDegree_fourth_le_card_mul_card_mul_maxCoeff_sq
  rw [hzero] at hmain
  have hM : (0 : ℝ) < (T.maxDegree : ℝ) := by exact_mod_cast T.maxDegree_pos
  norm_num at hmain
  exact (not_le_of_gt (pow_pos hM 4)) hmain

/-- Logarithmic form of the diagonal lower bound. -/
theorem two_log_maxDegree_sub_log_maxCoeff_le :
    2 * Real.log (T.maxDegree : ℝ) - Real.log (T.maxCoeff : ℝ) ≤
      (1 / 2 : ℝ) *
        (Real.log (Fintype.card T.Index : ℝ) + Real.log (Nat.card G : ℝ)) := by
  have hM : (0 : ℝ) < (T.maxDegree : ℝ) := by exact_mod_cast T.maxDegree_pos
  have hK : (0 : ℝ) < (T.maxCoeff : ℝ) := by exact_mod_cast T.maxCoeff_pos
  have hP : (0 : ℝ) < (Fintype.card T.Index : ℝ) := by exact_mod_cast Fintype.card_pos
  have hG : (0 : ℝ) < (Nat.card G : ℝ) := groupCard_pos (G := G)
  have hlog := Real.log_le_log (pow_pos hM 4)
    T.maxDegree_fourth_le_card_mul_card_mul_maxCoeff_sq
  rw [Real.log_pow, Real.log_mul (mul_ne_zero (ne_of_gt hP) (ne_of_gt hG))
    (ne_of_gt (pow_pos hK 2)), Real.log_mul (ne_of_gt hP) (ne_of_gt hG),
    Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- The upper logarithmic comparison `log K ≤ log M`. -/
theorem log_maxCoeff_le_log_maxDegree :
    Real.log (T.maxCoeff : ℝ) ≤ Real.log (T.maxDegree : ℝ) := by
  have hK : (0 : ℝ) < (T.maxCoeff : ℝ) := by exact_mod_cast T.maxCoeff_pos
  apply Real.log_le_log hK
  exact_mod_cast T.maxCoeff_le_maxDegree

/-- Exact error comparison for the upper maximal-Kronecker bound.  The right
hand side is precisely the centered logarithmic error of the maximal degree. -/
theorem maximal_upper_error_comparison (n d : ℝ) :
    Real.log (T.maxCoeff : ℝ) - (1 / 2 : ℝ) * Real.log (Nat.card G : ℝ) +
        d * Real.sqrt n ≤
      Real.log (T.maxDegree : ℝ) - (1 / 2 : ℝ) * Real.log (Nat.card G : ℝ) +
        d * Real.sqrt n := by
  linarith [T.log_maxCoeff_le_log_maxDegree]

/-- Exact error comparison for the lower maximal-Kronecker bound.  If the
maximal-degree error is `eM` and the centered logarithm of the index count is
`eP`, the centered logarithm of the maximal Kronecker coefficient is at least
`2*eM - eP/2`. -/
theorem maximal_lower_error_comparison (n d q : ℝ) :
    2 * (Real.log (T.maxDegree : ℝ) - (1 / 2 : ℝ) * Real.log (Nat.card G : ℝ) +
        d * Real.sqrt n) -
      (1 / 2 : ℝ) * (Real.log (Fintype.card T.Index : ℝ) - q * Real.sqrt n) ≤
    Real.log (T.maxCoeff : ℝ) - (1 / 2 : ℝ) * Real.log (Nat.card G : ℝ) +
      (2 * d + q / 2) * Real.sqrt n := by
  have h := T.two_log_maxDegree_sub_log_maxCoeff_le
  nlinarith

end Nonempty

end RealCharacterTable

/-- The two standard forms of the partition-rate constant in the lower bound
are equal: `π * √(2/3) / 2 = π / √6`. -/
theorem pi_mul_sqrt_two_div_three_div_two : Real.pi * Real.sqrt (2 / 3) / 2 =
    Real.pi / Real.sqrt 6 := by
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), h6]
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [h2, h3]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end LargestTypicalDegrees
