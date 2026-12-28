/-
Identification of the BBL transform on an integrated configuration polynomial.
-/
import BBLStabilityReduction

open scoped BigOperators ENNReal
open Finset

namespace LargestTypicalDegrees.Concentration.Phase20

open MvPolynomial
open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase16

variable {α : Type*}

/-- The squarefree exponent of a finite configuration. -/
noncomputable def finsetExponent (S : Finset α) : α →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

@[simp] lemma finsetExponent_apply [DecidableEq α] (S : Finset α) (i : α) :
    finsetExponent S i = if i ∈ S then 1 else 0 := by
  classical
  simp [finsetExponent, Finsupp.single_apply]

@[simp] lemma finsetExponent_degree (S : Finset α) :
    (finsetExponent S).degree = S.card := by
  classical
  simp [finsetExponent, map_sum]

lemma finsetExponent_insert [DecidableEq α] {S : Finset α} {i : α} (hi : i ∉ S) :
    finsetExponent (insert i S) = finsetExponent S + Finsupp.single i 1 := by
  classical
  simp [finsetExponent, Finset.sum_insert, hi, add_comm]

lemma finsetExponent_injective [DecidableEq α] :
    Function.Injective (finsetExponent : Finset α → α →₀ ℕ) := by
  intro S T h
  ext i
  have hi := congrArg (fun m : α →₀ ℕ => m i) h
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [finsetExponent_apply, hS, hT] at hi ⊢

lemma monomial_finsetExponent [DecidableEq α] (S : Finset α) (a : ℝ) :
    monomial (finsetExponent S) a = C a * ∏ i ∈ S, X i := by
  classical
  induction S using Finset.induction_on generalizing a with
  | empty => simp [finsetExponent]
  | @insert i S hi ih =>
      rw [finsetExponent_insert hi, monomial_add_single, pow_one, ih,
        Finset.prod_insert hi]
      ring

lemma monomial_option_finsetExponent [DecidableEq α] (S : Finset α) (a : ℝ) (t : ℕ) :
    monomial ((finsetExponent S).mapDomain Option.some + Finsupp.single none t) a =
      MvPolynomial.rename Option.some (C a * ∏ i ∈ S, X i) * X none ^ t := by
  rw [monomial_add_single, ← rename_monomial, monomial_finsetExponent]

lemma eval_monomial_mapDomain_finsetExponent [DecidableEq α] (S : Finset α)
    (a : ℝ) (z : Option α → ℝ) :
    MvPolynomial.eval z (monomial ((finsetExponent S).mapDomain Option.some) a) =
      a * ∏ i ∈ S, z (some i) := by
  rw [← rename_monomial, monomial_finsetExponent, eval_rename]
  simp [Function.comp_def]

lemma configurationPolynomial_eq_sum_monomial [Fintype α] [DecidableEq α]
    (p : PMF (Finset α)) :
    configurationPolynomial p = ∑ S : Finset α,
      monomial (finsetExponent S) (configurationWeight p S) := by
  unfold configurationPolynomial
  apply Finset.sum_congr rfl
  intro S hS
  exact (monomial_finsetExponent S _).symm

lemma coeff_configurationPolynomial_nonneg [Fintype α] [DecidableEq α]
    (p : PMF (Finset α)) (m : α →₀ ℕ) :
    0 ≤ coeff m (configurationPolynomial p) := by
  classical
  rw [configurationPolynomial_eq_sum_monomial, coeff_sum]
  apply Finset.sum_nonneg
  intro S hS
  by_cases h : finsetExponent S = m
  · simp [h, configurationWeight_nonneg]
  · simp [h]

lemma coeff_finsetExponent_configurationPolynomial [Fintype α] [DecidableEq α]
    (p : PMF (Finset α)) (S : Finset α) :
    coeff (finsetExponent S) (configurationPolynomial p) = configurationWeight p S := by
  classical
  rw [configurationPolynomial_eq_sum_monomial, coeff_sum]
  refine (Fintype.sum_eq_single S ?_).trans ?_
  · intro T hne
    have h : finsetExponent T ≠ finsetExponent S := by
      intro heq
      exact hne (finsetExponent_injective heq)
    simp [h]
  · simp

lemma exists_finset_of_mem_support_configurationPolynomial [Fintype α] [DecidableEq α]
    {p : PMF (Finset α)} {m : α →₀ ℕ}
    (hm : m ∈ (configurationPolynomial p).support) :
    ∃ S : Finset α, m = finsetExponent S := by
  classical
  rw [configurationPolynomial_eq_sum_monomial] at hm
  have hsub := MvPolynomial.support_sum hm
  simp only [Finset.mem_biUnion] at hsub
  obtain ⟨S, hS, hmS⟩ := hsub
  by_cases ha : configurationWeight p S = 0
  · simp [ha] at hmS
  · exact ⟨S, by simpa [support_monomial, ha] using hmS⟩

lemma configurationPolynomial_support_degree_le [Fintype α] [DecidableEq α]
    (p : PMF (Finset α)) :
    ∀ m ∈ (configurationPolynomial p).support, m.degree ≤ Fintype.card α := by
  intro m hm
  obtain ⟨S, rfl⟩ := exists_finset_of_mem_support_configurationPolynomial hm
  rw [finsetExponent_degree]
  exact Finset.card_le_univ S

lemma homogeneousMass_configurationPolynomial_pos [Fintype α] [DecidableEq α]
    {p : PMF (Finset α)} {r : ℕ} (hr : HasRankMass p r) :
    0 < homogeneousMass r (configurationPolynomial p) := by
  obtain ⟨S, hcard, hS⟩ := hr
  apply homogeneousMass_pos (coeff_configurationPolynomial_nonneg p)
  refine ⟨finsetExponent S, ?_, by simp [hcard]⟩
  rw [mem_support_iff, coeff_finsetExponent_configurationPolynomial]
  exact ne_of_gt (ENNReal.toReal_pos ((PMF.mem_support_iff p S).mp hS) (p.apply_ne_top S))

lemma bblF5_configurationPolynomial_adjacent [Fintype α] [DecidableEq α]
    (p : PMF (Finset α)) (k : ℕ) (hk : k + 1 ≤ Fintype.card α) :
    bblF5 (Fintype.card α) k (k + 1) (configurationPolynomial p) =
      C (bblFactorialConstant (Fintype.card α) 1) *
        bblWeightedAdjacentRankMixture p k := by
  classical
  apply MvPolynomial.funext
  intro z
  rw [configurationPolynomial_eq_sum_monomial, bblF5_sum, eval_sum]
  simp only [bblWeightedAdjacentRankMixture, weightedAdjacentRankMixture,
    rankPolynomialOn, eval_mul, eval_C, eval_add, eval_X, eval_rename,
    eval_rankConfigurationPolynomial, Function.comp_def]
  rw [Finset.mul_sum, Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hm : (finsetExponent S).degree ≤ Fintype.card α := by
    simp [Finset.card_le_univ S]
  rw [bblF5_monomial hk hm]
  by_cases h0 : S.card = k
  · by_cases h1 : S.card = k + 1
    · simp [h0, monomial_option_finsetExponent, bblFactorialConstant]
      ring
    · simp [h0, monomial_option_finsetExponent, bblFactorialConstant]
      ring
  · by_cases h1 : S.card = k + 1
    · simp [h1, eval_monomial_mapDomain_finsetExponent, bblFactorialConstant]
      ring
    · have hout : ¬(k ≤ S.card ∧ S.card ≤ k + 1) := by omega
      simp [h0, h1, hout]

end LargestTypicalDegrees.Concentration.Phase20
