/-
BOO principal minors vanish on sign-unbalanced finite site sets.

A nonzero permutation in the determinant expansion gives a bijection between
nonnegative and negative sites.  No skew-symmetry or analytic input is needed.
-/
import BooLPartitionFunction

noncomputable section

open scoped BigOperators Matrix ENNReal Nat NNReal Classical
open Finset

namespace LargestTypicalDegrees

open Concentration

lemma signs_of_booLSite_ne_zero {t : ℝ} {i j : ℤ} (h : booLSite t i j ≠ 0) :
    (0 ≤ i ∧ j < 0) ∨ (i < 0 ∧ 0 ≤ j) := by
  by_cases hi : 0 ≤ i
  · by_cases hj : 0 ≤ j
    · have hjN : ¬ j < 0 := not_lt_of_ge hj
      simp [booLSite, hi, hjN] at h
    · exact Or.inl ⟨hi, lt_of_not_ge hj⟩
  · have hiN : i < 0 := lt_of_not_ge hi
    by_cases hj : 0 ≤ j
    · exact Or.inr ⟨hiN, hj⟩
    · have hjN : j < 0 := lt_of_not_ge hj
      simp [booLSite, hi, hj] at h

/-- If the numbers of nonnegative and negative sites differ, the BOO principal
minor is zero. -/
theorem principalMinor_booLSite_eq_zero_of_signCard_ne
    (t : ℝ) (S : Finset ℤ)
    (hcard : Fintype.card {i : S // 0 ≤ (i : ℤ)} ≠
      Fintype.card {i : S // (i : ℤ) < 0}) :
    principalMinor (booLSiteMatrix t) S = 0 := by
  let M : Matrix S S ℝ := (booLSiteMatrix t).submatrix Subtype.val Subtype.val
  change M.det = 0
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ hσ
  have hprod : (∏ i, M (σ i) i) = 0 := by
    by_contra hne
    have hterm (i : S) : M (σ i) i ≠ 0 := by
      intro hi
      exact hne (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    let f : {i : S // 0 ≤ (i : ℤ)} → {i : S // (i : ℤ) < 0} :=
      fun i => ⟨σ i.1, by
        have ht := hterm i.1
        change booLSite t (σ i.1 : ℤ) (i.1 : ℤ) ≠ 0 at ht
        rcases signs_of_booLSite_ne_zero ht with h | h
        · exact (not_lt_of_ge i.2 h.2).elim
        · exact h.1⟩
    have hf : Function.Bijective f := by
      constructor
      · intro a b hab
        apply Subtype.ext
        apply σ.injective
        exact congrArg Subtype.val hab
      · intro j
        let i : S := σ.symm j.1
        have hσi : σ i = j.1 := σ.apply_symm_apply j.1
        have ht := hterm i
        rw [hσi] at ht
        change booLSite t (j.1 : ℤ) (i : ℤ) ≠ 0 at ht
        have hi : 0 ≤ (i : ℤ) := by
          rcases signs_of_booLSite_ne_zero ht with h | h
          · exact (not_le_of_gt j.2 h.1).elim
          · exact h.2
        refine ⟨⟨i, hi⟩, ?_⟩
        apply Subtype.ext
        exact hσi
    exact hcard (Fintype.card_of_bijective hf)
  rw [hprod, smul_zero]

/-- Contrapositive form: nonzero BOO weights can occur only on sign-balanced
finite site sets. -/
theorem signCard_eq_of_principalMinor_booLSite_ne_zero
    {t : ℝ} {S : Finset ℤ} (h : principalMinor (booLSiteMatrix t) S ≠ 0) :
    Fintype.card {i : S // 0 ≤ (i : ℤ)} = Fintype.card {i : S // (i : ℤ) < 0} := by
  by_contra hne
  exact h (principalMinor_booLSite_eq_zero_of_signCard_ne t S hne)

end LargestTypicalDegrees
