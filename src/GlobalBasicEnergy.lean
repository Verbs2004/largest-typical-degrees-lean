import GlobalMayaFirstVariation
import RoundedTableauInformation

/-!
# The basic global energy inequality for an actual Young diagram

This module combines the exact hook-energy identity, the nonnegative exterior
energy, the reference and Stirling errors, and the global height estimate.  Its
conclusion is an explicit inequality for the actual total interval energy.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The common global-height majorant for an actual arcsine/Maya discrepancy. -/
noncomputable def actualGlobalHeight (μ : YoungDiagram) (N : ℕ) : ℝ :=
  let t := arcsineScale μ.card
  Real.pi⁻¹ *
    √(intervalEnergy μ.card 1 (mayaPerturbation μ (smoothedArcsine t)) +
      totalIntervalEnergy μ.card (mayaPerturbation μ (smoothedArcsine t))) *
    √(1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ)))

/-- The global height is nonnegative. -/
theorem actualGlobalHeight_nonneg (μ : YoungDiagram) (N : ℕ) :
    0 ≤ actualGlobalHeight μ N := by
  unfold actualGlobalHeight
  positivity

/-- **Explicit basic energy inequality.**  Here `Q` is bounded by the actual
Plancherel information and the common global height; no `Q = O(t)` hypothesis is
assumed. -/
theorem actual_totalIntervalEnergy_le_basic
    (μ : YoungDiagram) {N : ℕ} (hcard : 0 < μ.card)
    (ht : 1 ≤ arcsineScale μ.card)
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw (arcsineScale μ.card)).radius ≤ N) (hNc : N ≤ μ.card) :
    totalIntervalEnergy μ.card
        (mayaPerturbation μ (smoothedArcsine (arcsineScale μ.card))) ≤
      tableauInformation μ -
        8 * arcsineScale μ.card / Real.pi ^ 2 * Real.log Real.pi +
      (209 + 9 * Real.log (2 * arcsineScale μ.card)) +
      (Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
        1 / (12 * (μ.card : ℝ))) + Real.log 2 +
      (2 * uniformFirstVariationBound + 2 * Real.log 2) * actualGlobalHeight μ N := by
  let t := arcsineScale μ.card
  let rho := smoothedArcsine t
  let x := mayaPerturbation μ rho
  let Q := totalIntervalEnergy μ.card x
  let V := ∑ i ∈ cellBox μ.card, truncPotential t (2 * μ.card) rho i * x i
  let D := binaryReferenceDiagonal μ.card rho
  let lin := binaryReferenceLinear μ.card rho x
  let W := arcsineExteriorEnergy t N x
  let E := arcsineFirstVariationError t (2 * μ.card) N x
  let R := profileEnergy (cellBox μ.card) t rho
  let F := factorialLinearDefect μ.card
  let B := actualGlobalHeight μ N
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hbox : (arcsineRoundedLaw t).radius ≤ μ.card := hN.trans hNc
  have hb := tableauInformation_eq_arcsineReference_add_intervalEnergy ht0 μ hbox
  change tableauInformation μ = R + F - 2 * V + Q - Real.log 2 * D - Real.log 2 * lin at hb
  have hfirst := actual_firstVariation_eq_exterior_add_error ht0 μ hrow hcol hN hNc
  change -2 * V = W + E at hfirst
  have hW : 0 ≤ W := arcsineExteriorEnergy_nonneg ht0 μ hrow hcol hN hNc
  have hB : 0 ≤ B := actualGlobalHeight_nonneg μ N
  have hU : ∀ j, |cumulativeDiscrepancy x N j| ≤ B := by
    intro j
    exact abs_cumulativeDiscrepancy_arcsine_le_globalHeight ht0 μ hrow hcol hN hNc j
  have hE : |E| ≤ 2 * B * uniformFirstVariationBound := by
    exact abs_arcsineFirstVariationError_le ht μ hrow hcol hN hNc hB hU
  have hlin : |lin| ≤ 2 * B := by
    exact abs_binaryReferenceLinear_arcsine_le_globalHeight ht0 μ hrow hcol hN hNc
  have hrho : ∀ i, i ∉ cellBox (arcsineRoundedLaw t).radius →
      rho i = vacuumProfile i := by
    intro i hi
    exact smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox ht0 (N := (arcsineRoundedLaw t).radius)
      le_rfl hi
  have hp := profileEnergy_cellBox_eq_of_le hbox t rho hrho
  have hR : |R - 8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)| ≤
      209 + 9 * Real.log (2 * t) := by
    have H := abs_arcsine_referenceEnergy_sub_main_le ht
    change |profileEnergy (cellBox (arcsineRoundedLaw t).radius) t rho -
      8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)| ≤ _ at H
    rw [← hp] at H
    exact H
  have hF : |F| ≤ Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
      1 / (12 * (μ.card : ℝ)) := by
    have H := abs_tableauInformation_sub_rescaledMayaEnergy_le (μ := μ) hcard
    rw [tableauInformation_eq_rescaledMayaEnergy_add_defect] at H
    simpa only [F, add_sub_cancel_left] using H
  have hD : |D - 8 * t / Real.pi ^ 2| ≤ 1 := by
    exact abs_binaryReferenceDiagonal_arcsine_sub_main_le_one_of_radius ht0 hbox
  have hlog20 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero]
  have hlinTerm : Real.log 2 * lin ≤ Real.log 2 * (2 * B) := by
    apply mul_le_mul_of_nonneg_left _ hlog20
    exact (le_abs_self lin).trans hlin
  have hDterm : Real.log 2 * D ≤ Real.log 2 * (8 * t / Real.pi ^ 2 + 1) := by
    apply mul_le_mul_of_nonneg_left _ hlog20
    have hDupper := (abs_le.mp hD).2
    linarith
  have hmain : -(8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)) +
      Real.log 2 * (8 * t / Real.pi ^ 2) = -8 * t / Real.pi ^ 2 * Real.log Real.pi := by
    rw [hlog2pi]
    ring
  have hQeq : Q = tableauInformation μ - R - F - W - E +
      Real.log 2 * D + Real.log 2 * lin := by
    linarith
  have hRlower := (abs_le.mp hR).1
  have hDupper := (abs_le.mp hD).2
  have hEupper : -E ≤ 2 * B * uniformFirstVariationBound := by
    have h := (abs_le.mp hE).1
    linarith
  have hFlower : -F ≤ Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
      1 / (12 * (μ.card : ℝ)) := by
    have h := (abs_le.mp hF).1
    linarith
  have hpre : Q ≤ tableauInformation μ -
      8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi) +
      (209 + 9 * Real.log (2 * t)) +
      (Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
        1 / (12 * (μ.card : ℝ))) + 2 * B * uniformFirstVariationBound +
      Real.log 2 * (8 * t / Real.pi ^ 2 + 1) + Real.log 2 * (2 * B) := by
    nlinarith [hQeq, hW, hRlower, hDterm, hEupper, hFlower, hlinTerm]
  have hEq : tableauInformation μ -
      8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi) +
      (209 + 9 * Real.log (2 * t)) +
      (Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
        1 / (12 * (μ.card : ℝ))) + 2 * B * uniformFirstVariationBound +
      Real.log 2 * (8 * t / Real.pi ^ 2 + 1) + Real.log 2 * (2 * B) =
    tableauInformation μ - 8 * t / Real.pi ^ 2 * Real.log Real.pi +
      (209 + 9 * Real.log (2 * t)) +
      (Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
        1 / (12 * (μ.card : ℝ))) + Real.log 2 +
      (2 * uniformFirstVariationBound + 2 * Real.log 2) * B := by
    linear_combination hmain
  change Q ≤ _
  dsimp only [B] at hB hU hE hlin hlinTerm hEupper hpre hEq
  dsimp only [t] at hpre hEq ⊢
  rw [← hEq]
  exact hpre

end LargestTypicalDegrees

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Exact basic decomposition of Plancherel information, with the maximal-degree
leading constant isolated. -/
theorem actual_tableauInformation_eq_basic
    (μ : YoungDiagram) {N : ℕ}
    (ht : 0 < arcsineScale μ.card)
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw (arcsineScale μ.card)).radius ≤ N) (hNc : N ≤ μ.card) :
    tableauInformation μ =
      8 * arcsineScale μ.card / Real.pi ^ 2 * Real.log Real.pi +
      totalIntervalEnergy μ.card
        (mayaPerturbation μ (smoothedArcsine (arcsineScale μ.card))) +
      arcsineExteriorEnergy (arcsineScale μ.card) N
        (mayaPerturbation μ (smoothedArcsine (arcsineScale μ.card))) +
      arcsineFirstVariationError (arcsineScale μ.card) (2 * μ.card) N
        (mayaPerturbation μ (smoothedArcsine (arcsineScale μ.card))) +
      (profileEnergy (cellBox μ.card) (arcsineScale μ.card)
          (smoothedArcsine (arcsineScale μ.card)) -
        8 * arcsineScale μ.card / Real.pi ^ 2 * Real.log (2 * Real.pi)) +
      factorialLinearDefect μ.card +
      Real.log 2 * (8 * arcsineScale μ.card / Real.pi ^ 2 -
        binaryReferenceDiagonal μ.card (smoothedArcsine (arcsineScale μ.card))) -
      Real.log 2 * binaryReferenceLinear μ.card
        (smoothedArcsine (arcsineScale μ.card))
        (mayaPerturbation μ (smoothedArcsine (arcsineScale μ.card))) := by
  let t := arcsineScale μ.card
  let rho := smoothedArcsine t
  let x := mayaPerturbation μ rho
  let Q := totalIntervalEnergy μ.card x
  let V := ∑ i ∈ cellBox μ.card, truncPotential t (2 * μ.card) rho i * x i
  let D := binaryReferenceDiagonal μ.card rho
  let lin := binaryReferenceLinear μ.card rho x
  let W := arcsineExteriorEnergy t N x
  let E := arcsineFirstVariationError t (2 * μ.card) N x
  let R := profileEnergy (cellBox μ.card) t rho
  let F := factorialLinearDefect μ.card
  have hbox : (arcsineRoundedLaw t).radius ≤ μ.card := hN.trans hNc
  have hb := tableauInformation_eq_arcsineReference_add_intervalEnergy ht μ hbox
  change tableauInformation μ = R + F - 2 * V + Q - Real.log 2 * D - Real.log 2 * lin at hb
  have hfirst := actual_firstVariation_eq_exterior_add_error ht μ hrow hcol hN hNc
  change -2 * V = W + E at hfirst
  have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_ne_zero]
  change tableauInformation μ = _
  dsimp only [t, rho, x, Q, V, D, lin, W, E, R, F] at *
  rw [hlog2pi]
  linear_combination hb + hfirst

end LargestTypicalDegrees
