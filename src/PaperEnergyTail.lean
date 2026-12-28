/-
Actual paper-shaped Poissonized energy tail and entropy consequences.

The only remaining analytic premise is the explicitly named leading-mean error
bound.  Clipped concentration, good-event probability, mean transfer, and all
numerical scale inequalities are discharged by the preceding modules.
-/
import PaperHalfWindow
import PlancherelEnergyTailCapstone

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory Real ProbabilityTheory Asymptotics

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.Poissonized
open LargestTypicalDegrees.PlancherelMaya

local instance instEnergyTailAllYoungDiagramsMeasurableSpace :
    MeasurableSpace AllYoungDiagrams := ⊤
local instance instEnergyTailAllYoungDiagramsDiscreteMeasurableSpace :
    DiscreteMeasurableSpace AllYoungDiagrams := ⟨fun _s => trivial⟩

/-- The remaining leading-mean input, stated at the exact actual-energy scale.
No theorem in this development asserts this predicate unconditionally. -/
def PaperMeanErrorBound (H meanConst : ℝ) : Prop :=
  ∀ t : ℝ≥0, 48 ≤ (t : ℝ) →
    |(∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ
        ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) - H * (t : ℝ)| ≤
      meanConst * (Real.log (t : ℝ)) ^ 2

/-- Actual energy tail above the explicit numerical threshold. -/
theorem measureReal_paperEnergyBadAt_le_at_meanError
    (t : ℝ≥0) {H meanConst C : ℝ} (hmeanConst : 0 ≤ meanConst) (hC : 0 ≤ C)
    (hmean : PaperMeanErrorBound H meanConst)
    (ht : paperHalfWindowThreshold meanConst C ≤ (t : ℝ))
    (hbad : (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
      (RankedGoodEvent (t : ℝ)
        (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance))ᶜ ≤
      C / (t : ℝ) ^ 10) :
    (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
        (paperEnergyBadAt H (t : ℝ)) ≤
      6 * Real.exp (-(1 / (4 * paperConcentrationLogConst)) *
        (Real.log ((t : ℝ) + 2)) ^ 2) + C / (t : ℝ) ^ 10 := by
  have ht48 : 48 ≤ (t : ℝ) := (fortyEight_le_paperHalfWindowThreshold meanConst C).trans ht
  have ht3 : 3 ≤ (t : ℝ) := by linarith
  let J := paperLagCutoff (t : ℝ)
  let R := goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance
  let F := clippedReferenceFunctional (t : ℝ) J R
  let B := clippedReferenceBound (t : ℝ) J R
  let good := RankedGoodEvent (t : ℝ) R
  have hJ : 1 ≤ J := one_le_paperLagCutoff (by linarith : 1 ≤ (t : ℝ))
  have hR : 0 ≤ R := add_nonneg (goodEventBernsteinHeight_nonneg ht3)
    besselArcsineCenteringAllowance_pos.le
  have hF : ∀ Λ, |F Λ| ≤ B := by
    intro Λ
    exact abs_clippedReferenceFunctional_le hR hJ Λ
  have hgood : MeasurableSet good := MeasurableSet.of_discrete
  have hδ : 0 ≤ goodEventLogError (t : ℝ) J R :=
    goodEventLogError_nonneg ht3 hR hJ
  have hgood_bound : ∀ Λ ∈ good,
      |F Λ - (rankedPaperMayaEnergy (t : ℝ) Λ - 0)| ≤
        goodEventLogError (t : ℝ) J R := by
    intro Λ hΛ
    rcases hΛ with ⟨hrow, hcol, hNc, hwin⟩
    have h := abs_paperMayaEnergy_sub_reference_clipped_le_log
      ht3 Λ.2.1 hrow hcol (arcsineRoundedLaw_radius_le_goodEventRadius ht3)
        hNc hJ hwin
    rw [sub_zero, abs_sub_comm]
    exact h
  have hmean' := hmean t ht48
  have hconc := measureReal_clippedConcentrationBad_paperScale_le t ht48
  have hscale := paper_halfWindow_scale t hmeanConst hC ht hbad
  exact measureReal_paperEnergyBadAt_le_of_clipped_concentration
    t ht3 H 0 (meanConst * (Real.log (t : ℝ)) ^ 2)
      (6 * Real.exp (-(1 / (4 * paperConcentrationLogConst)) *
        (Real.log ((t : ℝ) + 2)) ^ 2)) (C / (t : ℝ) ^ 10)
      B F hF good hgood hδ hgood_bound hmean' hconc hbad hscale

/-- Compatibility form through the integrated final good-event assembler.
Its existential constant is useful at one scale; the preceding uniform-constant
version is the one needed for the all-diagonal de-Poissonization argument. -/
theorem exists_paperEnergyBadAt_le_final_at_meanError
    (t : ℝ≥0) {H meanConst C : ℝ} (hmeanConst : 0 ≤ meanConst) (hC : 0 ≤ C)
    (hmean : PaperMeanErrorBound H meanConst)
    (ht : paperHalfWindowThreshold meanConst C ≤ (t : ℝ))
    (hbad : (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
      (RankedGoodEvent (t : ℝ)
        (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance))ᶜ ≤
      C / (t : ℝ) ^ 10) :
    ∃ D : ℝ, 0 ≤ D ∧
      (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
        (paperEnergyBadAt H (t : ℝ)) ≤
      6 * Real.exp (-(1 / (4 * paperConcentrationLogConst)) *
        (Real.log ((t : ℝ) + 2)) ^ 2) + D / (t : ℝ) ^ 10 := by
  have ht48 : 48 ≤ (t : ℝ) := (fortyEight_le_paperHalfWindowThreshold meanConst C).trans ht
  have hmean' := hmean t ht48
  have hconc := measureReal_clippedConcentrationBad_paperScale_le t ht48
  have hscale := paper_halfWindow_scale t hmeanConst hC ht hbad
  exact measureReal_paperEnergyBadAt_le_of_clipped_concentration_final
    t ht48 H (meanConst * (Real.log (t : ℝ)) ^ 2)
      (6 * Real.exp (-(1 / (4 * paperConcentrationLogConst)) *
        (Real.log ((t : ℝ) + 2)) ^ 2))
      (one_le_paperLagCutoff (by linarith : 1 ≤ (t : ℝ))) hmean' hconc hscale

/-- **Literal paper-shaped actual Poissonized energy tail**, conditional only on
`PaperMeanErrorBound`.  The finite segment below the numerical threshold is
absorbed into the inverse-tenth-power constant. -/
theorem exists_paper_poissonized_energy_bound_of_meanError
    {H meanConst : ℝ} (hmeanConst : 0 ≤ meanConst)
    (hmean : PaperMeanErrorBound H meanConst) :
    ∃ c A D : ℝ, 0 < c ∧ 0 ≤ A ∧ 0 ≤ D ∧ ∀ n : ℕ,
      (poissonizedPlancherelPMF (n + 1 : ℝ≥0)).toMeasure.real
        (rankedEnergyBad H (n + 1)) ≤
      A * Real.exp (-c * (Real.log (Real.sqrt (((n + 1 : ℕ) : ℝ)) + 2)) ^ 2) +
        D / (Real.sqrt (((n + 1 : ℕ) : ℝ))) ^ 10 := by
  obtain ⟨C, hC, hbad⟩ := exists_rankedGoodEvent_compl_le_inv_ten
  let T := paperHalfWindowThreshold meanConst C
  let D := C + T ^ 10
  have hT48 : 48 ≤ T := fortyEight_le_paperHalfWindowThreshold meanConst C
  have hT0 : 0 < T := by linarith
  have hD : 0 ≤ D := by
    exact add_nonneg hC (pow_nonneg hT0.le 10)
  have hcpos : 0 < 1 / (4 * paperConcentrationLogConst) := by
    have h := paperConcentrationLogConst_pos
    positivity
  have hTpow : 0 ≤ T ^ 10 := pow_nonneg hT0.le 10
  refine ⟨1 / (4 * paperConcentrationLogConst), 6, D,
    hcpos, by norm_num, hD, fun n => ?_⟩
  let t := diagonalScale n
  have ht0 : 0 < (t : ℝ) := by
    dsimp [t]
    rw [coe_diagonalScale]
    positivity
  by_cases ht : T ≤ (t : ℝ)
  · have ht48 : 48 ≤ (t : ℝ) := hT48.trans ht
    have h := measureReal_paperEnergyBadAt_le_at_meanError t hmeanConst hC hmean ht
      (hbad t ht48)
    have hdiag := paperEnergyBadAt_tail_diagonalScale n h
    change (poissonizedPlancherelPMF (n + 1 : ℝ≥0)).toMeasure.real
      (rankedEnergyBad H (n + 1)) ≤ _ at hdiag
    have hCD : C / (t : ℝ) ^ 10 ≤ D / (t : ℝ) ^ 10 := by
      apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (t : ℝ) ^ 10)
      dsimp [D]
      linarith [hTpow]
    have hadd := add_le_add_right hCD
      (6 * Real.exp (-(1 / (4 * paperConcentrationLogConst)) *
        (Real.log ((t : ℝ) + 2)) ^ 2))
    exact hdiag.trans (by simpa only [t, coe_diagonalScale] using hadd)
  · have htlt : (t : ℝ) < T := lt_of_not_ge ht
    have hprob : (poissonizedPlancherelPMF (n + 1 : ℝ≥0)).toMeasure.real
        (rankedEnergyBad H (n + 1)) ≤ 1 := measureReal_le_one
    apply hprob.trans
    have hpow : (t : ℝ) ^ 10 ≤ T ^ 10 := pow_le_pow_left₀ ht0.le htlt.le 10
    have hDone : 1 ≤ D / (t : ℝ) ^ 10 := by
      apply (le_div_iff₀ (by positivity : 0 < (t : ℝ) ^ 10)).2
      dsimp [D]
      nlinarith [sq_nonneg C]
    have hexp : 0 ≤ 6 * Real.exp (-(1 / (4 * paperConcentrationLogConst)) *
      (Real.log ((t : ℝ) + 2)) ^ 2) := by positivity
    have hfinal : 1 ≤ 6 * Real.exp (-(1 / (4 * paperConcentrationLogConst)) *
        (Real.log ((t : ℝ) + 2)) ^ 2) + D / (t : ℝ) ^ 10 := by
      linarith
    simpa only [t, coe_diagonalScale] using hfinal

/-- Standard-tableau entropy tail from the explicit mean hypothesis. -/
theorem standardTableauEntropyTail_of_paperMeanError
    {H meanConst : ℝ} (hmeanConst : 0 ≤ meanConst)
    (hmean : PaperMeanErrorBound H meanConst) :
    StandardTableauEntropyTail canonicalSymmetricSaxlPartitionTable H := by
  obtain ⟨c, A, D, hc, hA, hD, hbound⟩ :=
    exists_paper_poissonized_energy_bound_of_meanError hmeanConst hmean
  exact standardTableauEntropyTail_of_paper_poissonized_energy_bound hc hA hD hbound

/-- Almost-sure Plancherel entropy from the explicit mean hypothesis. -/
theorem almostSurePlancherelEntropy_of_paperMeanError
    {H meanConst : ℝ} (hmeanConst : 0 ≤ meanConst)
    (hmean : PaperMeanErrorBound H meanConst) :
    AlmostSurePlancherelEntropy.{u, 0}
      (fun n => (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table) H := by
  obtain ⟨c, A, D, hc, hA, hD, hbound⟩ :=
    exists_paper_poissonized_energy_bound_of_meanError hmeanConst hmean
  exact almostSurePlancherelEntropy_of_paper_poissonized_energy_bound hc hA hD hbound

end LargestTypicalDegrees.Concentration
