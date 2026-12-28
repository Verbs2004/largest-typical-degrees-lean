/-
Actual finite Bessel-window rank-conditional CNA and concentration.

The finite Bessel compression is a real symmetric contraction.  Its canonical
configuration law is therefore strong Rayleigh by the integrated contraction
determinant theorem.  No finite-dimensional law identification or additional
stability hypothesis is needed.
-/
import BesselWindowLaw
import RankConditionalCNAComplete

open scoped BigOperators ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees

open Concentration
open Concentration.Phase6
open Concentration.Phase7
open Concentration.Phase13
open Concentration.Phase20
open Concentration.Phase23

/-- Strong-Rayleigh stability of the actual finite Bessel-window PMF. -/
theorem strongRayleighRealPolynomial_besselWindowPMF (I : Finset ℤ) (x : ℝ) :
    StrongRayleighRealPolynomial
      (configurationPolynomial (besselWindowPMF I x)) := by
  exact strongRayleighRealPolynomial_configuration_of_contraction
    (hasProjectionGenerating_besselWindow I x)
    (besselWindowKernel_posSemidef I x)
    (one_sub_besselWindowKernel_posSemidef I x)

/-- Every positive-mass rank fiber of an actual finite Bessel-window law has
conditional negative association. -/
theorem rankConditionalCNA_besselWindowPMF (I : Finset ℤ) (x : ℝ)
    {mI : MeasurableSpace (Finset I)} [MeasurableSingletonClass (Finset I)] :
    RankConditionalCNA (mι := mI) (besselWindowPMF I x) := by
  exact rankConditionalCNA_of_strongRayleigh
    (strongRayleighRealPolynomial_besselWindowPMF I x)

/-- Adjacent-rank covering of the actual finite Bessel-window law, discharged
from its proved configuration-polynomial stability. -/
theorem adjacentRankCover_besselWindowPMF (I : Finset ℤ) (x : ℝ)
    [MeasurableSpace (Finset I)] [MeasurableSingletonClass (Finset I)]
    [MeasurableSpace (Finset (Option I))]
    [MeasurableSingletonClass (Finset (Option I))] :
    AdjacentRankCover (besselWindowPMF I x) := by
  exact adjacentRankCover_of_original_strongRayleigh_complete
    (besselWindowPMF I x) (strongRayleighRealPolynomial_besselWindowPMF I x)

/-- **Actual finite Bessel-window three-event concentration.**  SR, adjacent
rank covering, and rank-conditional CNA are all proved from the Bessel
contraction.  The remaining hypotheses concern only the test functional and
the necessary nondegeneracy of its total-count mean. -/
theorem besselWindow_measureReal_largeDeviation_le_three_mul_exp
    (I : Finset ℤ) (x : ℝ)
    {mI : MeasurableSpace (Finset I)} [MeasurableSingletonClass (Finset I)]
    [StandardBorelSpace (Finset I)]
    [MeasurableSpace (Finset (Option I))]
    [MeasurableSingletonClass (Finset (Option I))]
    {f : Finset I → ℝ} (hf : Measurable[mI] f)
    {B : ℝ} (hB : ∀ S, |f S| ≤ B)
    (hfLip : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1)
    (hμ : 0 < totalCountMean (besselWindowPMF I x))
    {a : ℝ} (ha : 0 ≤ a) :
    (besselWindowPMF I x).toMeasure.real
        {S | a ≤ f S - (∫ T, f T ∂(besselWindowPMF I x).toMeasure)} ≤
      3 * Real.exp (-a ^ 2 /
        (16 * (a + 2 * totalCountMean (besselWindowPMF I x)))) := by
  exact measureReal_largeDeviation_le_three_mul_exp_of_strongRayleigh
    (strongRayleighRealPolynomial_besselWindowPMF I x) hf hB hfLip hμ ha

end LargestTypicalDegrees
