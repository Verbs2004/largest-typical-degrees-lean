/-
Strong-Rayleigh stability of every positive-mass rank conditional.

The single-rank case of the integrated BBL transform isolates exactly one
homogeneous component. Stable homogenization and iterated differentiation are
imported from the unconditional original-SR development.
-/
import OriginalSRComplete
import RankConditionPolynomial

open scoped BigOperators ENNReal
open Finset

namespace LargestTypicalDegrees.Concentration.Phase23

open MvPolynomial
open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase16
open LargestTypicalDegrees.Concentration.Phase20

variable {α : Type*}

/-- The diagonal `p = q = k` BBL transform is a nonzero scalar multiple of the
rank-`k` configuration polynomial (with its unused auxiliary variable). -/
theorem bblF5_configurationPolynomial_single [Fintype α] [DecidableEq α]
    (p : PMF (Finset α)) (k : ℕ) (hk : k ≤ Fintype.card α) :
    bblF5 (Fintype.card α) k k (configurationPolynomial p) =
      C (bblFactorialConstant (Fintype.card α) 0 *
        (Nat.choose (Fintype.card α) k : ℝ)⁻¹) * rankPolynomialOn p k := by
  classical
  apply MvPolynomial.funext
  intro z
  rw [configurationPolynomial_eq_sum_monomial, bblF5_sum, eval_sum]
  simp only [rankPolynomialOn, eval_mul, eval_C, eval_rename,
    eval_rankConfigurationPolynomial, Function.comp_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hm : (finsetExponent S).degree ≤ Fintype.card α := by
    simp [Finset.card_le_univ S]
  rw [bblF5_monomial hk hm]
  by_cases hcard : S.card = k
  · simp [hcard, bblFactorialConstant]
    rw [eval_monomial_mapDomain_finsetExponent]
    ring
  · have hout : ¬(k ≤ S.card ∧ S.card ≤ k) := by omega
    simp [hcard, hout]

/-- Original strong-Rayleigh stability passes to the actual normalized rank
polynomial on every positive-mass rank. -/
theorem strongRayleighRealPolynomial_normalizedRankPolynomialOn
    [Fintype α] [DecidableEq α] {p : PMF (Finset α)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (k : ℕ) (hk : HasRankMass p k) :
    StrongRayleighRealPolynomial (normalizedRankPolynomialOn p k hk) := by
  have hkd : k ≤ Fintype.card α := by
    obtain ⟨S, hcard, hS⟩ := hk
    rw [← hcard]
    exact Finset.card_le_univ S
  have h1 : StrongRayleighRealPolynomial
      (optionHomogenization (Fintype.card α) (configurationPolynomial p)) :=
    stableOptionHomogenization α (Fintype.card α) (configurationPolynomial p)
      (configurationPolynomial_support_degree_le p)
      (coeff_configurationPolynomial_nonneg p) hSR
  have h5 : StrongRayleighRealPolynomial
      (bblF5 (Fintype.card α) k k (configurationPolynomial p)) :=
    bblF5_stable_of_positive_masses (le_refl k) hkd
      (configurationPolynomial_support_degree_le p) h1
      (stableOptionPDerivIter α)
      (homogeneousMass_configurationPolynomial_pos hk)
      (homogeneousMass_configurationPolynomial_pos hk)
  rw [bblF5_configurationPolynomial_single p k hkd] at h5
  have hrank : StrongRayleighRealPolynomial (rankPolynomialOn p k) :=
    strongRayleighRealPolynomial_of_C_mul h5
  exact strongRayleighRealPolynomial_C_mul hrank
    (inv_ne_zero (ne_of_gt (rankMass_pos hk)))

/-- The configuration polynomial of each actual positive-mass rank conditional
is strong Rayleigh, with no extra model hypothesis. -/
theorem strongRayleighRealPolynomial_cardConditionPMF
    [Fintype α] [DecidableEq α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    {p : PMF (Finset α)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (k : ℕ) (hk : HasRankMass p k) :
    StrongRayleighRealPolynomial
      (configurationPolynomial (cardConditionPMF p k hk)) := by
  apply strongRayleighRealPolynomial_of_rename_injective
    (Option.some_injective α)
  rw [← normalizedRankPolynomialOn_eq_cardCondition]
  exact strongRayleighRealPolynomial_normalizedRankPolynomialOn hSR k hk

end LargestTypicalDegrees.Concentration.Phase23
