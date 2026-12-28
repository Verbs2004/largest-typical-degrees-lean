/-
Good-event estimates for the actual Poisson-scale Maya energy.

Only deterministic Maya/support facts are used.  In particular, none of the
results below assumes the positive-`t` BOO identification or a covering law.
-/
import GoodEventClippedBounds
import GlobalMayaFirstVariation
import PlancherelEnergySecondMoment

noncomputable section

open scoped BigOperators Topology NNReal ENNReal
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.RandomizedRounding
open LargestTypicalDegrees.PlancherelMaya

/-- At every real scale, not only the rank-matched square-root scale, the
paper's Maya energy is the profile energy of the actual Maya configuration. -/
theorem paperMayaEnergy_eq_profileEnergy (t : ℝ) (μ : YoungDiagram) :
    paperMayaEnergy t μ = profileEnergy (cellBox μ.card) t
      (fun i => (eta μ i : ℝ)) := by
  rw [paperMayaEnergy, profileEnergy_eq_particleHole,
    ← mayaLogEnergy_eq_two_lowerInteraction]
  have hsize : (∑ i ∈ cellBox μ.card, ((i : ℝ) + 1 / 2) *
      ((eta μ i : ℝ) - vacuumProfile i)) = (μ.card : ℝ) := by
    simpa only [← vacuum_cast_eq_vacuumProfile, cellBox_eq_supportBox,
      siteBox_eq_supportBox] using maya_size_etaBox μ
  rw [hsize]
  ring

/-- Exact arcsine/reference expansion of the actual energy at an arbitrary
Poisson scale.  There is no factorial defect because this statement concerns
`Y_t`, rather than tableau information. -/
theorem paperMayaEnergy_eq_arcsineReference_add_intervalEnergy
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram)
    (hbox : (arcsineRoundedLaw t).radius ≤ μ.card) :
    paperMayaEnergy t μ =
      profileEnergy (cellBox μ.card) t (smoothedArcsine t) -
      2 * (∑ i ∈ cellBox μ.card,
        truncPotential t (2 * μ.card) (smoothedArcsine t) i *
          mayaPerturbation μ (smoothedArcsine t) i) +
      totalIntervalEnergy μ.card (mayaPerturbation μ (smoothedArcsine t)) -
      Real.log 2 * binaryReferenceDiagonal μ.card (smoothedArcsine t) -
      Real.log 2 * binaryReferenceLinear μ.card (smoothedArcsine t)
        (mayaPerturbation μ (smoothedArcsine t)) := by
  rw [paperMayaEnergy_eq_profileEnergy]
  apply profileEnergy_eq_reference_add_intervalEnergy
  · intro i
    rcases eta_eq_zero_or_one μ i with hi | hi <;> simp [hi]
  · intro i hi
    exact smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox ht hbox hi
  · intro i hi
    exact eta_cast_eq_vacuumProfile_of_notMem_cellBox hi
  · exact sum_mayaPerturbation_arcsine ht μ hbox

/-- The actual finite-window good event for a Young diagram at scale `t`. -/
def MayaWindowGood {t : ℝ} (μ : YoungDiagram) (N : ℕ) (R : ℝ) : Prop :=
  WindowGood N R (mayaPerturbation μ (smoothedArcsine t))

/-- The first-variation error is linear in the good-event height. -/
theorem abs_arcsineFirstVariationError_le_of_mayaWindowGood
    {t : ℝ} (ht : 1 ≤ t) (μ : YoungDiagram) {N : ℕ} {R : ℝ}
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card)
    (hgood : MayaWindowGood (t := t) μ N R) :
    |arcsineFirstVariationError t (2 * μ.card) N
      (mayaPerturbation μ (smoothedArcsine t))| ≤
      2 * R * uniformFirstVariationBound := by
  have ht0 : 0 < t := by linarith
  obtain ⟨hx, hsum⟩ := mayaPerturbation_supportBox_arcsine ht0 μ hrow hcol hN hNc
  have hall := allIntervalGood_of_windowGood hx hgood
  have hU := abs_cumulativeDiscrepancy_le_of_allIntervalGood hx hsum hall
  exact abs_arcsineFirstVariationError_le ht μ hrow hcol hN hNc
    (allIntervalGood_nonneg hall) hU

/-- The centered binary linear term is also linear in the good-event height. -/
theorem abs_binaryReferenceLinear_arcsine_le_of_mayaWindowGood
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram) {N : ℕ} {R : ℝ}
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card)
    (hgood : MayaWindowGood (t := t) μ N R) :
    |binaryReferenceLinear μ.card (smoothedArcsine t)
      (mayaPerturbation μ (smoothedArcsine t))| ≤ 2 * R := by
  have hbox : (arcsineRoundedLaw t).radius ≤ μ.card := hN.trans hNc
  obtain ⟨hx, hsum⟩ := mayaPerturbation_supportBox_arcsine ht μ hrow hcol hN hNc
  have hall := allIntervalGood_of_windowGood hx hgood
  apply abs_binaryReferenceLinear_arcsine_le_two ht μ hbox R
    (allIntervalGood_nonneg hall)
  intro r _hr
  have H := hall (-(μ.card : ℤ)) r
  rw [intervalSum, sum_Ico_int_eq_sum_range] at H
  exact H

/-- The total exterior potential weight on a finite window. -/
noncomputable def arcsineExteriorPotentialSum (t : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ supportBox N, arcsinePotentialCorrection t (i : ℝ)

/-- A cumulative-height bound controls the exterior energy by the explicitly
displayed exterior potential weight.  Estimating that weight at the paper's
`N_0` cutoff is a separate analytic step and is not hidden here. -/
theorem abs_arcsineExteriorEnergy_le_of_cumulative_bound
    {t R : ℝ} {N : ℕ} (ht : 0 < t) (x : ℤ → ℝ)
    (hU : ∀ j, |cumulativeDiscrepancy x N j| ≤ R) :
    |arcsineExteriorEnergy t N x| ≤
      2 * R * arcsineExteriorPotentialSum t N := by
  let G : ℤ → ℝ := fun i => arcsinePotentialCorrection t (i : ℝ)
  have hG (i : ℤ) : 0 ≤ G i := arcsinePotentialCorrection_nonneg ht i
  change |arcsineExteriorEnergy t N x| ≤
    2 * R * ∑ i ∈ supportBox N, G i
  unfold arcsineExteriorEnergy
  calc
    |-2 * ∑ i ∈ supportBox N, G i * cumulativeDiscrepancy x N i| =
        2 * |∑ i ∈ supportBox N, G i * cumulativeDiscrepancy x N i| := by
      rw [abs_mul]
      norm_num
    _ ≤ 2 * ∑ i ∈ supportBox N,
        |G i * cumulativeDiscrepancy x N i| := by
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 2 * ∑ i ∈ supportBox N, R * G i := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i _hi
      calc
        |G i * cumulativeDiscrepancy x N i| =
            G i * |cumulativeDiscrepancy x N i| := by
          rw [abs_mul, abs_of_nonneg (hG i)]
        _ ≤ G i * R := mul_le_mul_of_nonneg_left (hU i) (hG i)
        _ = R * G i := by ring
    _ = 2 * R * ∑ i ∈ supportBox N, G i := by
      have hs : (∑ i ∈ supportBox N, R * G i) =
          R * ∑ i ∈ supportBox N, G i := by
        rw [Finset.mul_sum]
      rw [hs]
      ring

/-- The whole first-variation term on the actual good event, with the exterior
potential sum kept explicit rather than replaced by an unproved estimate. -/
theorem abs_firstVariation_le_of_mayaWindowGood
    {t : ℝ} (ht : 1 ≤ t) (μ : YoungDiagram) {N : ℕ} {R : ℝ}
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card)
    (hgood : MayaWindowGood (t := t) μ N R) :
    |-2 * (∑ i ∈ cellBox μ.card,
      truncPotential t (2 * μ.card) (smoothedArcsine t) i *
        mayaPerturbation μ (smoothedArcsine t) i)| ≤
      2 * R * arcsineExteriorPotentialSum t N +
        2 * R * uniformFirstVariationBound := by
  have ht0 : 0 < t := by linarith
  obtain ⟨hx, hsum⟩ := mayaPerturbation_supportBox_arcsine ht0 μ hrow hcol hN hNc
  have hall := allIntervalGood_of_windowGood hx hgood
  have hU := abs_cumulativeDiscrepancy_le_of_allIntervalGood hx hsum hall
  have hdecomp := actual_firstVariation_eq_exterior_add_error ht0 μ hrow hcol hN hNc
  have hE := abs_arcsineFirstVariationError_le_of_mayaWindowGood
    ht μ hrow hcol hN hNc hgood
  have hW := abs_arcsineExteriorEnergy_le_of_cumulative_bound
    ht0 (mayaPerturbation μ (smoothedArcsine t)) hU
  rw [hdecomp]
  calc
    |arcsineExteriorEnergy t N (mayaPerturbation μ (smoothedArcsine t)) +
        arcsineFirstVariationError t (2 * μ.card) N
          (mayaPerturbation μ (smoothedArcsine t))| ≤
      |arcsineExteriorEnergy t N (mayaPerturbation μ (smoothedArcsine t))| +
        |arcsineFirstVariationError t (2 * μ.card) N
          (mayaPerturbation μ (smoothedArcsine t))| := abs_add_le _ _
    _ ≤ 2 * R * arcsineExteriorPotentialSum t N +
        2 * R * uniformFirstVariationBound := add_le_add hW hE

end LargestTypicalDegrees.Concentration
