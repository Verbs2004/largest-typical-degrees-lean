import StableOptionHomogenization
import StablePDeriv

/-!
# Unconditional original strong-Rayleigh to adjacent-rank covering

Both stable-polynomial closure principles are proved in the imported modules.
The direct BBL rank-truncation and downstream covering theorems are reused
without adding any further hypotheses.
-/

open scoped BigOperators ENNReal
open Finset

namespace LargestTypicalDegrees.Concentration.Phase20

open MvPolynomial
open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase16

variable {α : Type*}

/-- Original strong Rayleigh gives the exact BBL weighted adjacent-rank
stability input, with no remaining closure hypotheses. -/
theorem bblWeightedAdjacentStability_of_strongRayleigh_complete
    [Fintype α] [DecidableEq α] {p : PMF (Finset α)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p)) :
    BBLWeightedAdjacentStability p :=
  bblWeightedAdjacentStability_of_strongRayleigh hSR
    (stableOptionHomogenization α) (stableOptionPDerivIter α)

/-- Unconditional original strong-Rayleigh to adjacent-rank covering. -/
theorem adjacentRankCover_of_original_strongRayleigh_complete
    [Fintype α] [DecidableEq α] (p : PMF (Finset α))
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    [MeasurableSpace (Finset (Option α))]
    [MeasurableSingletonClass (Finset (Option α))]
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p)) :
    AdjacentRankCover p :=
  adjacentRankCover_of_original_strongRayleigh p hSR
    (stableOptionHomogenization α) (stableOptionPDerivIter α)

end LargestTypicalDegrees.Concentration.Phase20
