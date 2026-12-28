/-
Original strong-Rayleigh stability to the exact BBL adjacent-rank input.

The algebraic rank truncation and both reversal steps are unconditional in the
local modules.  The two remaining analytic closure principles are explicit
parameters; neither is asserted as an axiom or a theorem here.
-/
import BBLConfiguration

open scoped BigOperators ENNReal
open Finset

namespace LargestTypicalDegrees.Concentration.Phase20

open MvPolynomial
open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase16

variable {α : Type*}

/-- Stable homogenization for real polynomials with nonnegative coefficients.
This is BBL Theorem 4.5, specialized to the operation used here. -/
def StableOptionHomogenization (α : Type*) : Prop :=
  ∀ (d : ℕ) (f : MvPolynomial α ℝ),
    (∀ m ∈ f.support, m.degree ≤ d) →
    (∀ m, 0 ≤ coeff m f) →
    StrongRayleighRealPolynomial f →
      StrongRayleighRealPolynomial (optionHomogenization d f)

lemma strongRayleighRealPolynomial_of_C_mul {β : Type*} {c : ℝ}
    {f : MvPolynomial β ℝ}
    (h : StrongRayleighRealPolynomial (C c * f)) :
    StrongRayleighRealPolynomial f := by
  intro z hz
  have h' := h z hz
  rw [eval₂_mul, eval₂_C] at h'
  exact (mul_ne_zero_iff.mp h').2

/-- The exact original-SR to BBL-weighted-adjacent-stability reduction.  The
only remaining inputs are the two named stable-polynomial closure principles. -/
theorem bblWeightedAdjacentStability_of_strongRayleigh
    [Fintype α] [DecidableEq α] {p : PMF (Finset α)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hhom : StableOptionHomogenization α)
    (hder : StableOptionPDerivIter α) :
    BBLWeightedAdjacentStability p := by
  intro k hk1 hk0
  have hk : k + 1 ≤ Fintype.card α := card_succ_le_card_of_hasRankMass hk1
  have h1 : StrongRayleighRealPolynomial
      (optionHomogenization (Fintype.card α) (configurationPolynomial p)) :=
    hhom (Fintype.card α) (configurationPolynomial p)
      (configurationPolynomial_support_degree_le p)
      (coeff_configurationPolynomial_nonneg p) hSR
  have h5 : StrongRayleighRealPolynomial
      (bblF5 (Fintype.card α) k (k + 1) (configurationPolynomial p)) :=
    bblF5_stable_of_positive_masses (Nat.le_succ k) hk
      (configurationPolynomial_support_degree_le p) h1 hder
      (homogeneousMass_configurationPolynomial_pos hk0)
      (homogeneousMass_configurationPolynomial_pos hk1)
  have hscaled : StrongRayleighRealPolynomial
      (C (bblFactorialConstant (Fintype.card α) 1) *
        bblWeightedAdjacentRankMixture p k) := by
    rw [← bblF5_configurationPolynomial_adjacent p k hk]
    exact h5
  exact strongRayleighRealPolynomial_of_C_mul hscaled

/-- Connection to the accepted downstream theorem.  This is a consequence of
the direct derivation above, not a substitute for it. -/
theorem adjacentRankCover_of_original_strongRayleigh
    [Fintype α] [DecidableEq α] (p : PMF (Finset α))
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    [MeasurableSpace (Finset (Option α))]
    [MeasurableSingletonClass (Finset (Option α))]
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hhom : StableOptionHomogenization α)
    (hder : StableOptionPDerivIter α) :
    AdjacentRankCover p := by
  apply adjacentRankCover_of_bblWeightedStability p
  exact bblWeightedAdjacentStability_of_strongRayleigh hSR hhom hder

end LargestTypicalDegrees.Concentration.Phase20
