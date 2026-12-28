/-
The exact remaining BBL weighted two-rank stability input and its covering
consequence.
-/
import AdjacentRankCoverSR
import AdjacentRankStability

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees.Concentration.Phase16

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The binomial-weighted adjacent two-rank polynomial from BBL Lemma 4.16,
with `p = k` and `q = k+1`. -/
noncomputable def bblWeightedAdjacentRankMixture (p : PMF (Finset ι)) (k : ℕ) :
    MvPolynomial (Option ι) ℝ :=
  weightedAdjacentRankMixture p k
    ((Nat.choose (Fintype.card ι) k : ℝ)⁻¹)
    ((Nat.choose (Fintype.card ι) (k + 1) : ℝ)⁻¹)

/-- Exact analytic input remaining after the compiled stability/covariance/
Feder--Mihail/Strassen chain.  BBL Lemma 4.16 derives this from
`StrongRayleighRealPolynomial (configurationPolynomial p)`; that derivation is
not asserted in this module. -/
def BBLWeightedAdjacentStability (p : PMF (Finset ι)) : Prop :=
  ∀ (k : ℕ) (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k),
    StrongRayleighRealPolynomial (bblWeightedAdjacentRankMixture p k)

lemma card_succ_le_card_of_hasRankMass {p : PMF (Finset ι)} {k : ℕ}
    (hk1 : HasRankMass p (k + 1)) : k + 1 ≤ Fintype.card ι := by
  obtain ⟨S, hcard, hS⟩ := hk1
  rw [← hcard]
  exact Finset.card_le_univ S

lemma bbl_lower_weight_pos {p : PMF (Finset ι)} {k : ℕ}
    (hk1 : HasRankMass p (k + 1)) :
    0 < ((Nat.choose (Fintype.card ι) k : ℝ)⁻¹) := by
  apply inv_pos.mpr
  have hk : k ≤ Fintype.card ι :=
    (Nat.le_succ k).trans (card_succ_le_card_of_hasRankMass hk1)
  exact_mod_cast Nat.choose_pos hk

lemma bbl_upper_weight_pos {p : PMF (Finset ι)} {k : ℕ}
    (hk1 : HasRankMass p (k + 1)) :
    0 < ((Nat.choose (Fintype.card ι) (k + 1) : ℝ)⁻¹) := by
  apply inv_pos.mpr
  exact_mod_cast Nat.choose_pos (card_succ_le_card_of_hasRankMass hk1)

/-- The BBL weighted input gives stability of every literal normalized
rank-conditional adjacent mixture. -/
theorem normalizedAdjacentRankMixture_stable_of_bbl {p : PMF (Finset ι)}
    (h : BBLWeightedAdjacentStability p) (k : ℕ)
    (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k) :
    StrongRayleighRealPolynomial (normalizedAdjacentRankMixture p k hk1 hk0) := by
  apply strongRayleighRealPolynomial_normalizedAdjacentRankMixture_of_weighted
    hk1 hk0 (bbl_lower_weight_pos hk1) (bbl_upper_weight_pos hk1)
  exact h k hk1 hk0

/-- **Final covering theorem.**  The only remaining hypothesis is the exact
BBL weighted two-rank stability statement; normalized-mixture stability,
fixed-rank NA, stochastic order, and the one-site coupling are all proved in
the local modules. -/
theorem adjacentRankCover_of_bblWeightedStability (p : PMF (Finset ι))
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    [MeasurableSpace (Finset (Option ι))] [MeasurableSingletonClass (Finset (Option ι))]
    (h : BBLWeightedAdjacentStability p) : AdjacentRankCover p := by
  apply adjacentRankCover_of_normalized_stable p
  intro k hk1 hk0
  exact normalizedAdjacentRankMixture_stable_of_bbl h k hk1 hk0

end LargestTypicalDegrees.Concentration.Phase16
