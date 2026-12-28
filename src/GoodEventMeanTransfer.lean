/-
Mean transfer for the actual bounded clipped Maya functional.

This uses the accepted actual second-moment theorem.  It does not estimate the
bad probability: that probability remains explicitly in the conclusion.
-/
import GoodEventExterior
import PlancherelEnergySecondMomentFinal
import RoundedTableauInformation

noncomputable section

open scoped BigOperators Topology NNReal ENNReal Classical
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees LargestTypicalDegrees.Poissonized
open LargestTypicalDegrees.RandomizedRounding
open LargestTypicalDegrees.PlancherelMaya

local instance instGoodEventAllYoungDiagramsMeasurableSpace :
    MeasurableSpace AllYoungDiagrams := ⊤
local instance instGoodEventAllYoungDiagramsDiscreteMeasurableSpace :
    DiscreteMeasurableSpace AllYoungDiagrams := ⟨fun _s => trivial⟩

/-- The actual ranked good event at the paper cutoff. -/
def RankedGoodEvent (t : ℝ) (R : ℝ) : Set AllYoungDiagrams :=
  {Λ | Λ.2.1.rowLen 0 ≤ goodEventRadius t ∧
    Λ.2.1.colLen 0 ≤ goodEventRadius t ∧
    goodEventRadius t ≤ Λ.2.1.card ∧
    MayaWindowGood (t := t) Λ.2.1 (goodEventRadius t) R}

/-- Reference/diagonal expression plus the actual clipped quadratic energy. -/
noncomputable def clippedReferenceFunctional (t : ℝ) (J : ℕ) (R : ℝ)
    (Λ : AllYoungDiagrams) : ℝ :=
  profileEnergy (cellBox (goodEventRadius t)) t (smoothedArcsine t) +
    clippedWindowEnergy R hookCoeff (Finset.Icc 2 J)
      (startBox (goodEventRadius t)) (mayaPerturbation Λ.2.1 (smoothedArcsine t)) -
    Real.log 2 * binaryReferenceDiagonal (goodEventRadius t) (smoothedArcsine t)

/-- A global bound for `clippedReferenceFunctional`, valid off the good event
as well as on it. -/
noncomputable def clippedReferenceBound (t : ℝ) (J : ℕ) (R : ℝ) : ℝ :=
  |profileEnergy (cellBox (goodEventRadius t)) t (smoothedArcsine t)| +
    2 * R ^ 2 * ((2 * goodEventRadius t + J : ℕ) : ℝ) *
      (1 + Real.log (J : ℝ)) +
    |Real.log 2 * binaryReferenceDiagonal (goodEventRadius t) (smoothedArcsine t)|

lemma abs_clippedReferenceFunctional_le
    {t R : ℝ} {J : ℕ} (hR : 0 ≤ R) (hJ : 1 ≤ J) (Λ : AllYoungDiagrams) :
    |clippedReferenceFunctional t J R Λ| ≤ clippedReferenceBound t J R := by
  let Ref := profileEnergy (cellBox (goodEventRadius t)) t (smoothedArcsine t)
  let Q := clippedWindowEnergy R hookCoeff (Finset.Icc 2 J)
    (startBox (goodEventRadius t)) (mayaPerturbation Λ.2.1 (smoothedArcsine t))
  let D := Real.log 2 * binaryReferenceDiagonal (goodEventRadius t) (smoothedArcsine t)
  have hQ : |Q| ≤ 2 * R ^ 2 * ((2 * goodEventRadius t + J : ℕ) : ℝ) *
      (1 + Real.log (J : ℝ)) :=
    abs_clippedWindowEnergy_startBox_le hR hJ _
  change |Ref + Q - D| ≤ |Ref| +
    2 * R ^ 2 * ((2 * goodEventRadius t + J : ℕ) : ℝ) *
      (1 + Real.log (J : ℝ)) + |D|
  have htri : |Ref + Q - D| ≤ |Ref| + |Q| + |D| := by
    have h1 := abs_add_le (Ref + Q) (-D)
    have h2 := abs_add_le Ref Q
    rw [abs_neg] at h1
    simp only [sub_eq_add_neg] at h1 ⊢
    linarith
  exact htri.trans (add_le_add (add_le_add le_rfl hQ) le_rfl)

lemma goodEventLogError_nonneg {t R : ℝ} {J : ℕ}
    (ht : 3 ≤ t) (hR : 0 ≤ R) (hJ : 1 ≤ J) :
    0 ≤ goodEventLogError t J R := by
  have hlog : 0 ≤ Real.log t := by
    have H : 1 ≤ Real.log t := by
      have H := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans ht)
      simpa using H
    linarith
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hU : 0 ≤ uniformFirstVariationBound := uniformFirstVariationBound_nonneg
  unfold goodEventLogError goodEventTailBound
  positivity

/-- **Actual clipped-energy mean transfer.**  The deterministic error is fully
proved.  The complementary probability is the actual Poissonized Plancherel
measure of the ranked good event's complement; no BOO or covering assertion is
inserted to estimate it. -/
theorem abs_integral_rankedPaperMayaEnergy_sub_clippedReference_le
    (t : ℝ≥0) (ht : 3 ≤ (t : ℝ)) {J : ℕ} (hJ : 1 ≤ J)
    {R : ℝ} (hR : 0 ≤ R) :
    |(∫ Λ, rankedPaperMayaEnergy (t : ℝ) Λ
        ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure) -
      (∫ Λ, clippedReferenceFunctional (t : ℝ) J R Λ
        ∂(poissonizedPlancherelPMF (t ^ 2)).toMeasure)| ≤
    goodEventLogError (t : ℝ) J R +
      (2 * (1600 * (t : ℝ) ^ 4 * (Real.log (t : ℝ)) ^ 2 +
        (clippedReferenceBound (t : ℝ) J R) ^ 2)) ^ (1 / 2 : ℝ) *
      ((poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
        (RankedGoodEvent (t : ℝ) R)ᶜ) ^ (1 / 2 : ℝ) := by
  let F := clippedReferenceFunctional (t : ℝ) J R
  let B := clippedReferenceBound (t : ℝ) J R
  let good := RankedGoodEvent (t : ℝ) R
  have hF : ∀ Λ, |F Λ| ≤ B := by
    intro Λ
    exact abs_clippedReferenceFunctional_le hR hJ Λ
  have hgood : MeasurableSet good := MeasurableSet.of_discrete
  have hδ : 0 ≤ goodEventLogError (t : ℝ) J R :=
    goodEventLogError_nonneg ht hR hJ
  have hgood_bound : ∀ Λ ∈ good,
      |rankedPaperMayaEnergy (t : ℝ) Λ - F Λ| ≤ goodEventLogError (t : ℝ) J R := by
    intro Λ hΛ
    rcases hΛ with ⟨hrow, hcol, hNc, hwin⟩
    exact abs_paperMayaEnergy_sub_reference_clipped_le_log
      ht Λ.2.1 hrow hcol (arcsineRoundedLaw_radius_le_goodEventRadius ht)
        hNc hJ hwin
  exact abs_integral_rankedPaperMayaEnergy_sub_le_of_good_event
    t ht F B hF good hgood hδ hgood_bound

end LargestTypicalDegrees.Concentration
