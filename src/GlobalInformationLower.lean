import GlobalActualBootstrap
import GlobalMayaLowerBound

/-!
# Global information lower envelope

The actual quadratic lower bound is inserted into the exact information
identity.  The conclusion is the paper's `2*d*t - error ≤ I` form with every
error term explicit.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Hook-weighted truncation error at scale `t` and cutoff `J`. -/
noncomputable def arcsineTruncationError (t : ℝ) (J : ℕ) : ℝ :=
  4 * ((J : ℝ) + 1) + t / (J : ℝ)

/-- Pairing error with an explicit cumulative-energy majorant `E`. -/
noncomputable def arcsinePairingError (t : ℝ) (J N : ℕ) (E : ℝ) : ℝ :=
  (2 / Real.pi) * √(384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) * √E

/-- **Global information lower envelope.**  No information upper bound is
assumed; the quadratic energy appears only inside the pairing majorant. -/
theorem actual_tableauInformation_lower_envelope
    (μ : YoungDiagram) {J N : ℕ} (hcard : 0 < μ.card)
    (ht : 1 ≤ arcsineScale μ.card)
    (hJ : 1 ≤ J) (hN1 : 1 ≤ N) (hJN : J ≤ N)
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw (arcsineScale μ.card)).radius ≤ N) (hNc : N ≤ μ.card) :
    2 * maximalDegreeConstant * arcsineScale μ.card -
      arcsineTruncationError (arcsineScale μ.card) J -
      arcsinePairingError (arcsineScale μ.card) J N
        (2 * (8 * arcsineScale μ.card / Real.pi ^ 2 + 1 +
          totalIntervalEnergy μ.card (mayaPerturbation μ
            (smoothedArcsine (arcsineScale μ.card)))) +
        4 * (1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))) / Real.pi ^ 2) -
      (209 + 9 * Real.log (2 * arcsineScale μ.card)) -
      (Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
        1 / (12 * (μ.card : ℝ))) - Real.log 2 -
      (2 * uniformFirstVariationBound + 2 * Real.log 2) * actualGlobalHeight μ N ≤
      tableauInformation μ := by
  let t := arcsineScale μ.card
  let rho := smoothedArcsine t
  let x := mayaPerturbation μ rho
  let Q := totalIntervalEnergy μ.card x
  let T := ∑ h ∈ Finset.Icc 2 J, hookCoeff h * intervalEnergy μ.card h x
  let E0 := 2 * (8 * t / Real.pi ^ 2 + 1 + Q) +
    4 * (1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))) / Real.pi ^ 2
  let A := arcsineTruncationError t J
  let P := arcsinePairingError t J N E0
  let B := actualGlobalHeight μ N
  let R := profileEnergy (cellBox μ.card) t rho
  let D := binaryReferenceDiagonal μ.card rho
  let lin := binaryReferenceLinear μ.card rho x
  let W := arcsineExteriorEnergy t N x
  let E := arcsineFirstVariationError t (2 * μ.card) N x
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hbox : (arcsineRoundedLaw t).radius ≤ μ.card := hN.trans hNc
  have hlow := actual_arcsine_truncated_intervalEnergy_lower_envelope
    ht0 μ hJ hN1 hJN hrow hcol hN hNc
  change t * sturmianWeightedProfileEnergy - A - P ≤ T at hlow
  have hx : ∀ i ∉ supportBox μ.card, x i = 0 := by
    intro i hi
    have hi' : i ∉ cellBox μ.card := by simpa only [cellBox_eq_supportBox] using hi
    change (eta μ i : ℝ) - rho i = 0
    have hrhoi : rho i = vacuumProfile i :=
      smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox ht0 hbox hi'
    rw [eta_cast_eq_vacuumProfile_of_notMem_cellBox hi', hrhoi]
    ring
  have hsum : ∑ i ∈ supportBox μ.card, x i = 0 := by
    simpa only [cellBox_eq_supportBox, x] using sum_mayaPerturbation_arcsine ht0 μ hbox
  have hsplit := totalIntervalEnergy_eq_truncated_add_tail hx hsum J
  change Q = T + ∑' h : ℕ, if J < h then hookCoeff h * intervalEnergy μ.card h x else 0 at hsplit
  have htail : 0 ≤ ∑' h : ℕ, if J < h then hookCoeff h * intervalEnergy μ.card h x else 0 := by
    apply tsum_nonneg
    intro h
    split_ifs
    · exact mul_nonneg (hookCoeff_nonneg_all h) (intervalEnergy_nonneg _ _ _)
    · exact le_rfl
  have hTQ : T ≤ Q := by linarith
  have hQlow : t * sturmianWeightedProfileEnergy - A - P ≤ Q := hlow.trans hTQ
  have hdecomp := actual_tableauInformation_eq_basic μ ht0 hrow hcol hN hNc
  change tableauInformation μ = 8 * t / Real.pi ^ 2 * Real.log Real.pi + Q + W + E +
    (R - 8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)) + factorialLinearDefect μ.card +
    Real.log 2 * (8 * t / Real.pi ^ 2 - D) - Real.log 2 * lin at hdecomp
  have hW : 0 ≤ W := arcsineExteriorEnergy_nonneg ht0 μ hrow hcol hN hNc
  have hB : 0 ≤ B := actualGlobalHeight_nonneg μ N
  have hU : ∀ j, |cumulativeDiscrepancy x N j| ≤ B := by
    intro j
    exact abs_cumulativeDiscrepancy_arcsine_le_globalHeight ht0 μ hrow hcol hN hNc j
  have hE : |E| ≤ 2 * B * uniformFirstVariationBound :=
    abs_arcsineFirstVariationError_le ht μ hrow hcol hN hNc hB hU
  have hlin : |lin| ≤ 2 * B :=
    abs_binaryReferenceLinear_arcsine_le_globalHeight ht0 μ hrow hcol hN hNc
  have hrho : ∀ i, i ∉ cellBox (arcsineRoundedLaw t).radius →
      rho i = vacuumProfile i := by
    intro i hi
    exact smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox ht0
      (N := (arcsineRoundedLaw t).radius) le_rfl hi
  have hp := profileEnergy_cellBox_eq_of_le hbox t rho hrho
  have hR : |R - 8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)| ≤
      209 + 9 * Real.log (2 * t) := by
    have H := abs_arcsine_referenceEnergy_sub_main_le ht
    change |profileEnergy (cellBox (arcsineRoundedLaw t).radius) t rho -
      8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)| ≤ _ at H
    rw [← hp] at H
    exact H
  have hF : |factorialLinearDefect μ.card| ≤
      Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
        1 / (12 * (μ.card : ℝ)) := by
    have H := abs_tableauInformation_sub_rescaledMayaEnergy_le (μ := μ) hcard
    rw [tableauInformation_eq_rescaledMayaEnergy_add_defect] at H
    simpa only [add_sub_cancel_left] using H
  have hD : |D - 8 * t / Real.pi ^ 2| ≤ 1 :=
    abs_binaryReferenceDiagonal_arcsine_sub_main_le_one_of_radius ht0 hbox
  have hlog20 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hE' : -E ≤ 2 * B * uniformFirstVariationBound := by
    have h := (abs_le.mp hE).1
    linarith
  have hlin' : -(Real.log 2 * (2 * B)) ≤ -(Real.log 2 * lin) := by
    have h : lin ≤ 2 * B := (le_abs_self lin).trans hlin
    have hm := mul_le_mul_of_nonneg_left h hlog20
    nlinarith
  have hD' : -Real.log 2 ≤ Real.log 2 * (8 * t / Real.pi ^ 2 - D) := by
    have h : -1 ≤ 8 * t / Real.pi ^ 2 - D := by
      have hd := (abs_le.mp hD).2
      linarith
    have hm := mul_le_mul_of_nonneg_left h hlog20
    nlinarith
  have hmain : 2 * maximalDegreeConstant * t =
      8 * t / Real.pi ^ 2 * Real.log Real.pi + t * sturmianWeightedProfileEnergy := by
    have H := maximalDegreeConstant_mul_two t
    linear_combination H
  change 2 * maximalDegreeConstant * t - A - P - (209 + 9 * Real.log (2 * t)) -
    (Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
      1 / (12 * (μ.card : ℝ))) - Real.log 2 -
    (2 * uniformFirstVariationBound + 2 * Real.log 2) * B ≤ tableauInformation μ
  have hR' := (abs_le.mp hR).1
  have hF' := (abs_le.mp hF).1
  dsimp only [t] at *
  nlinarith [hdecomp, hQlow, hW, hE', hlin', hD', hmain, hR', hF']

end LargestTypicalDegrees
