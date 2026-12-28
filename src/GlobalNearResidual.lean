import GlobalErrorComponents

/-!
# Near-maximizer integer residual

The residual is retained rather than discarded.  It is bounded by the
near-maximizer information excess plus the same explicit cutoff error already
used for the global maximum.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter Asymptotics

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Weighted integer residual at the actual arcsine means. -/
noncomputable def arcsineResidualEnergy (t : ℝ) (J : ℕ) (μ : YoungDiagram) : ℝ :=
  ∑ h ∈ Finset.Icc 2 J, hookCoeff h *
    (∑' a : ℤ, roundingResidual (integerWindowCount (eta μ) a h)
      (arcsineWindowMean t h a))

/-- All cutoff errors except the information excess. -/
noncomputable def actualCutoffErrorTerms (Cinfo : ℝ) (n N : ℕ) : ℝ :=
  let t := arcsineScale n
  10 * t ^ ((2 : ℝ) / 3) +
    actualPairingConstant Cinfo * (1 + Real.log (N : ℝ)) * t ^ ((2 : ℝ) / 3) +
    (209 + 9 * Real.log (2 * t)) +
    (Real.log (n : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
      1 / (12 * (n : ℝ))) + Real.log 2 +
    actualHeightConstant Cinfo *
      √(1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))) * √t

/-- The residual is bounded by information excess and the basic energy error. -/
theorem actual_residual_le_information_excess_basic
    (μ : YoungDiagram) {J N : ℕ} (hcard : 0 < μ.card)
    (ht : 1 ≤ arcsineScale μ.card)
    (hJ : 1 ≤ J) (hN1 : 1 ≤ N) (hJN : J ≤ N)
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw (arcsineScale μ.card)).radius ≤ N) (hNc : N ≤ μ.card) :
    arcsineResidualEnergy (arcsineScale μ.card) J μ ≤
      tableauInformation μ - 2 * maximalDegreeConstant * arcsineScale μ.card +
      arcsineTruncationError (arcsineScale μ.card) J +
      arcsinePairingError (arcsineScale μ.card) J N
        (2 * (8 * arcsineScale μ.card / Real.pi ^ 2 + 1 +
          totalIntervalEnergy μ.card (mayaPerturbation μ
            (smoothedArcsine (arcsineScale μ.card)))) +
        4 * (1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))) / Real.pi ^ 2) +
      (209 + 9 * Real.log (2 * arcsineScale μ.card)) +
      (Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
        1 / (12 * (μ.card : ℝ))) + Real.log 2 +
      (2 * uniformFirstVariationBound + 2 * Real.log 2) * actualGlobalHeight μ N := by
  let t := arcsineScale μ.card
  let rho := smoothedArcsine t
  let x := mayaPerturbation μ rho
  let Q := totalIntervalEnergy μ.card x
  let T := ∑ h ∈ Finset.Icc 2 J, hookCoeff h * intervalEnergy μ.card h x
  let R := arcsineResidualEnergy t J μ
  let E0 := 2 * (8 * t / Real.pi ^ 2 + 1 + Q) +
    4 * (1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))) / Real.pi ^ 2
  let A := arcsineTruncationError t J
  let P := arcsinePairingError t J N E0
  let B := actualGlobalHeight μ N
  have ht0 : 0 < t := by dsimp [t]; linarith
  have hbox : (arcsineRoundedLaw t).radius ≤ μ.card := hN.trans hNc
  have hlow := actual_arcsine_truncated_intervalEnergy_lower_bound_discharged
    ht0 μ hJ hN1 hJN hrow hcol hN hNc
  change t * sturmianWeightedProfileEnergy + R - A - P ≤ T at hlow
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
  have hQlow : t * sturmianWeightedProfileEnergy + R - A - P ≤ Q := hlow.trans hTQ
  have hbase := actual_totalIntervalEnergy_le_basic μ hcard ht hrow hcol hN hNc
  change Q ≤ tableauInformation μ - 8 * t / Real.pi ^ 2 * Real.log Real.pi +
    (209 + 9 * Real.log (2 * t)) +
    (Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
      1 / (12 * (μ.card : ℝ))) + Real.log 2 +
    (2 * uniformFirstVariationBound + 2 * Real.log 2) * B at hbase
  have hmain : 2 * maximalDegreeConstant * t =
      8 * t / Real.pi ^ 2 * Real.log Real.pi + t * sturmianWeightedProfileEnergy := by
    have H := maximalDegreeConstant_mul_two t
    linear_combination H
  change R ≤ tableauInformation μ - 2 * maximalDegreeConstant * t + A + P +
    (209 + 9 * Real.log (2 * t)) +
    (Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
      1 / (12 * (μ.card : ℝ))) + Real.log 2 +
    (2 * uniformFirstVariationBound + 2 * Real.log 2) * B
  nlinarith [hQlow, hbase, hmain]

/-- Residual bound at the paper's cutoff, before the numerical logarithm
comparisons. -/
theorem actual_residual_le_information_excess_cutoff
    (μ : YoungDiagram) {N : ℕ} {Cinfo : ℝ} (hCinfo : 0 < Cinfo)
    (hcard : 0 < μ.card) (ht : 1 ≤ arcsineScale μ.card)
    (hN1 : 1 ≤ N) (hJN : maximalDegreeCutoff (arcsineScale μ.card) ≤ N)
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw (arcsineScale μ.card)).radius ≤ N) (hNc : N ≤ μ.card)
    (hinfo : tableauInformation μ ≤ Cinfo * arcsineScale μ.card)
    (hLt : 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ)) ≤
      arcsineScale μ.card) :
    arcsineResidualEnergy (arcsineScale μ.card)
        (maximalDegreeCutoff (arcsineScale μ.card)) μ ≤
      tableauInformation μ - 2 * maximalDegreeConstant * arcsineScale μ.card +
        actualCutoffErrorTerms Cinfo μ.card N := by
  let t := arcsineScale μ.card
  let J := maximalDegreeCutoff t
  have hJ := (maximalDegreeCutoff_bounds ht).1
  have hJupper := (maximalDegreeCutoff_bounds ht).2.1
  have H := actual_residual_le_information_excess_basic μ hcard ht hJ hN1 hJN
    hrow hcol hN hNc
  have hc := actual_error_components_bootstrapped μ hCinfo hcard ht hJ hN1 hJN
    hJupper hrow hcol hN hNc hinfo hLt
  have hA := arcsineTruncationError_cutoff_le ht
  change arcsineResidualEnergy t J μ ≤ tableauInformation μ -
    2 * maximalDegreeConstant * t + arcsineTruncationError t J +
    arcsinePairingError t J N _ + (209 + 9 * Real.log (2 * t)) +
    (Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
      1 / (12 * (μ.card : ℝ))) + Real.log 2 +
    (2 * uniformFirstVariationBound + 2 * Real.log 2) * actualGlobalHeight μ N at H
  change arcsineResidualEnergy t J μ ≤ tableauInformation μ -
    2 * maximalDegreeConstant * t + actualCutoffErrorTerms Cinfo μ.card N
  unfold actualCutoffErrorTerms
  change arcsineTruncationError t J ≤ 10 * t ^ ((2 : ℝ) / 3) at hA
  dsimp only [t, J] at *
  nlinarith [H, hc.1, hc.2, hA]

end LargestTypicalDegrees
