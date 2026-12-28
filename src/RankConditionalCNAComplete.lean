/-
Rank-conditional CNA and the unconditional SR concentration assembly.

The only probabilistic hypothesis on the configuration law in the main theorem
is strong-Rayleigh stability of its actual configuration polynomial.  Adjacent
rank covering and rank-conditional CNA are both proved, not assumed.
-/
import CylinderPinningNA
import TailCovering
import OriginalSRComplete

open scoped BigOperators ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration.Phase23

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7
open LargestTypicalDegrees.Concentration.Phase12
open LargestTypicalDegrees.Concentration.Phase13
open LargestTypicalDegrees.Concentration.Phase20

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Original SR implies rank-conditional CNA for the actual rank fibers.** -/
theorem rankConditionalCNA_of_strongRayleigh
    {mα : MeasurableSpace (Finset α)} [MeasurableSingletonClass (Finset α)]
    {p : PMF (Finset α)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p)) :
    RankConditionalCNA (mι := mα) p := by
  intro k hk
  apply conditionalNegativeAssociation_of_strongRayleigh_fixedRank
    (cardConditionPMF p k hk)
  · exact weightFixedRank_configurationWeight_of_hasFixedRank
      (hasFixedRank_cardConditionPMF hk)
  · exact strongRayleighRealPolynomial_cardConditionPMF hSR k hk

/-- Three-event Gauss--Poisson concentration from actual original SR alone.
The generic theorem's adjacent-rank-cover and rank-CNA arguments are discharged
by the two proved theorems above. -/
theorem measureReal_largeDeviation_le_three_mul_exp_of_strongRayleigh
    {mα : MeasurableSpace (Finset α)} [MeasurableSingletonClass (Finset α)]
    [StandardBorelSpace (Finset α)]
    [MeasurableSpace (Finset (Option α))]
    [MeasurableSingletonClass (Finset (Option α))]
    {p : PMF (Finset α)} {f : Finset α → ℝ}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hf : Measurable[mα] f) {B : ℝ} (hB : ∀ S, |f S| ≤ B)
    (hfLip : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1)
    (hμ : 0 < totalCountMean p) {a : ℝ} (ha : 0 ≤ a) :
    p.toMeasure.real {S | a ≤ f S - (∫ T, f T ∂p.toMeasure)} ≤
      3 * Real.exp (-a ^ 2 / (16 * (a + 2 * totalCountMean p))) := by
  exact measureReal_largeDeviation_le_three_mul_exp_of_rankCNA hSR
    (adjacentRankCover_of_original_strongRayleigh_complete p hSR)
    (rankConditionalCNA_of_strongRayleigh hSR) hf hB hfLip hμ ha

end LargestTypicalDegrees.Concentration.Phase23
