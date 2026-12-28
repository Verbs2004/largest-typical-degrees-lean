import GlobalMayaSupport
import ReferenceEnergyFinal

/-!
# Explicit cumulative-discrepancy energy for an actual Maya configuration

The global height estimate and the lag-one binary identity give a self-bound
on `intervalEnergy 1 + totalIntervalEnergy`.  Young's inequality turns it into
an explicit linear bound, without assuming a priori that the quadratic energy
is `O(t)`.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The diagonal of the arcsine reference differs from its leading term by at
most one on any support box containing the rounded law. -/
theorem abs_binaryReferenceDiagonal_arcsine_sub_main_le_one_of_radius
    {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : (arcsineRoundedLaw t).radius ≤ N) :
    |binaryReferenceDiagonal N (smoothedArcsine t) - 8 * t / Real.pi ^ 2| ≤ 1 := by
  have hdiag := binaryReferenceDiagonal_arcsine ht hN
  rw [hdiag]
  have H := abs_diffAbsMoment_arcsine_sub_le t
  rw [continuousDiffAbsMoment_eq ht.le] at H
  change |(1 / 2 : ℝ) * diffAbsMoment (arcsineRoundedLaw t) -
    8 * t / Real.pi ^ 2| ≤ 1
  calc
    _ = |(1 / 2 : ℝ) * (diffAbsMoment (arcsineRoundedLaw t) -
        16 * t / Real.pi ^ 2)| := by congr 1; ring
    _ = (1 / 2 : ℝ) * |diffAbsMoment (arcsineRoundedLaw t) -
        16 * t / Real.pi ^ 2| := by rw [abs_mul]; norm_num
    _ ≤ (1 / 2 : ℝ) * 2 := mul_le_mul_of_nonneg_left H (by norm_num)
    _ = 1 := by norm_num

/-- A left-anchored partial sum is the centered cumulative discrepancy. -/
theorem sum_range_mayaPerturbation_eq_cumulativeDiscrepancy
    {x : ℤ → ℝ} {N : ℕ} (hx : ∀ i ∉ supportBox N, x i = 0) (r : ℕ) :
    (∑ k ∈ Finset.range r, x (-(N : ℤ) + (k : ℤ))) =
      cumulativeDiscrepancy x N (-(N : ℤ) + (r : ℤ)) := by
  have hbase : cumulativeDiscrepancy x N (-(N : ℤ) - 1) = 0 := by
    simp [cumulativeDiscrepancy]
  have hx0 : x (-(N : ℤ) - 1) = 0 := by
    apply hx
    simp [supportBox]
  have hstep := cumulativeDiscrepancy_step x N (-(N : ℤ) - 1)
  have hzero : cumulativeDiscrepancy x N (-(N : ℤ)) = 0 := by
    rw [show -(N : ℤ) - 1 + 1 = -(N : ℤ) by ring, hbase, hx0] at hstep
    linarith
  rw [← sum_Ico_int_eq_sum_range]
  change intervalSum x (-(N : ℤ)) r = _
  rw [intervalSum_eq_cumulativeDiscrepancy_diff, hzero]
  ring

/-- **Explicit energy majorant for an actual arcsine/Maya discrepancy.**  All
support and zero-charge hypotheses are discharged from the side lengths. -/
theorem hHalfEnergy_cumulativeDiscrepancy_arcsine_le
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram) {N : ℕ}
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card) :
    hHalfEnergy (cumulativeDiscrepancy
      (mayaPerturbation μ (smoothedArcsine t)) N) ≤
      2 * (binaryReferenceDiagonal N (smoothedArcsine t) +
        totalIntervalEnergy N (mayaPerturbation μ (smoothedArcsine t))) +
      4 * (1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))) / Real.pi ^ 2 := by
  let rho := smoothedArcsine t
  let x := mayaPerturbation μ rho
  let Q := totalIntervalEnergy N x
  let D := binaryReferenceDiagonal N rho
  let L := 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))
  let S := intervalEnergy N 1 x + Q
  let B := Real.pi⁻¹ * √S * √L
  obtain ⟨hx, hsum⟩ := mayaPerturbation_supportBox_arcsine ht μ hrow hcol hN hNc
  have hE : hHalfEnergy (cumulativeDiscrepancy x N) ≤ S := by
    rw [hHalfEnergy_cumulativeDiscrepancy_eq hx]
    exact inverseSquare_intervalEnergy_le hx hsum
  have hQ : 0 ≤ Q := totalIntervalEnergy_nonneg N x
  have hE1 : 0 ≤ intervalEnergy N 1 x := intervalEnergy_nonneg N 1 x
  have hS : 0 ≤ S := add_nonneg hE1 hQ
  have hL : 0 ≤ L := by
    dsimp [L]
    have hn : (1 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * N + 1 by omega)
    have harg : 1 ≤ Real.pi * ((2 * N + 1 : ℕ) : ℝ) := by
      nlinarith [Real.pi_gt_three]
    have := Real.log_nonneg harg
    linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hcum (j : ℤ) : |cumulativeDiscrepancy x N j| ≤ B := by
    exact abs_cumulativeDiscrepancy_le hx hsum j
  have hlin : |binaryReferenceLinear N rho x| ≤ 2 * B := by
    apply abs_binaryReferenceLinear_le_two N rho x (antitone_smoothedArcsine ht)
      (smoothedArcsine_nonneg t) (smoothedArcsine_le_one t)
    · intro i hi
      exact hx i (by rwa [cellBox_eq_supportBox] at hi)
    · simpa only [cellBox_eq_supportBox] using hsum
    · exact hB
    · intro r hr
      rw [sum_range_mayaPerturbation_eq_cumulativeDiscrepancy hx]
      exact hcum _
  have heta : ∀ i, (eta μ i : ℝ) = 0 ∨ (eta μ i : ℝ) = 1 := by
    intro i
    rcases eta_eq_zero_or_one μ i with hi | hi <;> simp [hi]
  have hcenter := sum_sq_sub_eq_binaryReference N rho (fun i => (eta μ i : ℝ)) heta
  change (∑ i ∈ cellBox N, x i ^ 2) = D + binaryReferenceLinear N rho x at hcenter
  have hE1eq : intervalEnergy N 1 x = D + binaryReferenceLinear N rho x := by
    rw [intervalEnergy_one]
    rw [cellBox_eq_supportBox] at hcenter
    exact hcenter
  have hSbound : S ≤ D + Q + 2 * B := by
    have hlin' := le_abs_self (binaryReferenceLinear N rho x)
    dsimp [S]
    rw [hE1eq]
    linarith
  have hsqrtS : √S ^ 2 = S := Real.sq_sqrt hS
  have hYoung : 2 * (Real.pi⁻¹ * √L) * √S ≤ S / 2 + 2 * (Real.pi⁻¹ * √L) ^ 2 := by
    nlinarith [sq_nonneg (√S - 2 * (Real.pi⁻¹ * √L))]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hBform : 2 * B = 2 * (Real.pi⁻¹ * √L) * √S := by
    dsimp [B]
    ring
  rw [hBform] at hSbound
  have hmain : S ≤ 2 * (D + Q) + 4 * (Real.pi⁻¹ * √L) ^ 2 := by
    nlinarith
  have hsq : (Real.pi⁻¹ * √L) ^ 2 = L / Real.pi ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hL]
    ring
  rw [hsq] at hmain
  change hHalfEnergy (cumulativeDiscrepancy x N) ≤ _
  apply hE.trans
  dsimp [S, D, Q, L, rho, x] at hmain ⊢
  simpa only [mul_div_assoc] using hmain

/-- The same energy majorant with the arcsine diagonal replaced by its explicit
leading-term-plus-one upper bound. -/
theorem hHalfEnergy_cumulativeDiscrepancy_arcsine_le_main
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram) {N : ℕ}
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card) :
    hHalfEnergy (cumulativeDiscrepancy
      (mayaPerturbation μ (smoothedArcsine t)) N) ≤
      2 * (8 * t / Real.pi ^ 2 + 1 +
        totalIntervalEnergy N (mayaPerturbation μ (smoothedArcsine t))) +
      4 * (1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))) / Real.pi ^ 2 := by
  have H := hHalfEnergy_cumulativeDiscrepancy_arcsine_le ht μ hrow hcol hN hNc
  have hD := abs_binaryReferenceDiagonal_arcsine_sub_main_le_one_of_radius ht hN
  have hDle : binaryReferenceDiagonal N (smoothedArcsine t) ≤
      8 * t / Real.pi ^ 2 + 1 := by
    have := (abs_le.mp hD).2
    linarith
  linarith

end LargestTypicalDegrees

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Global height bound written entirely with the cardinality-box energies. -/
theorem abs_cumulativeDiscrepancy_arcsine_le_globalHeight
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram) {N : ℕ}
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card) (j : ℤ) :
    |cumulativeDiscrepancy (mayaPerturbation μ (smoothedArcsine t)) N j| ≤
      Real.pi⁻¹ *
        √(intervalEnergy μ.card 1 (mayaPerturbation μ (smoothedArcsine t)) +
          totalIntervalEnergy μ.card (mayaPerturbation μ (smoothedArcsine t))) *
        √(1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))) := by
  let x := mayaPerturbation μ (smoothedArcsine t)
  obtain ⟨hx, hsum⟩ := mayaPerturbation_supportBox_arcsine ht μ hrow hcol hN hNc
  have H := abs_cumulativeDiscrepancy_le hx hsum j
  rw [intervalEnergy_eq_of_le hNc hx, totalIntervalEnergy_eq_of_le hNc hx] at H
  exact H

/-- The centered binary linear term is bounded by the same global height,
again with all support and zero-charge bookkeeping discharged. -/
theorem abs_binaryReferenceLinear_arcsine_le_globalHeight
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram) {N : ℕ}
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card) :
    |binaryReferenceLinear μ.card (smoothedArcsine t)
      (mayaPerturbation μ (smoothedArcsine t))| ≤
      2 * (Real.pi⁻¹ *
        √(intervalEnergy μ.card 1 (mayaPerturbation μ (smoothedArcsine t)) +
          totalIntervalEnergy μ.card (mayaPerturbation μ (smoothedArcsine t))) *
        √(1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ)))) := by
  let rho := smoothedArcsine t
  let x := mayaPerturbation μ rho
  let S := intervalEnergy N 1 x + totalIntervalEnergy N x
  let B := Real.pi⁻¹ * √S *
    √(1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ)))
  obtain ⟨hx, hsum⟩ := mayaPerturbation_supportBox_arcsine ht μ hrow hcol hN hNc
  have hS : 0 ≤ S := add_nonneg (intervalEnergy_nonneg N 1 x)
    (totalIntervalEnergy_nonneg N x)
  have hL : 0 ≤ 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ)) := by
    have hn : (1 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * N + 1 by omega)
    have harg : 1 ≤ Real.pi * ((2 * N + 1 : ℕ) : ℝ) := by
      nlinarith [Real.pi_gt_three]
    have := Real.log_nonneg harg
    linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hlin : |binaryReferenceLinear N rho x| ≤ 2 * B := by
    apply abs_binaryReferenceLinear_le_two N rho x (antitone_smoothedArcsine ht)
      (smoothedArcsine_nonneg t) (smoothedArcsine_le_one t)
    · intro i hi
      exact hx i (by rwa [cellBox_eq_supportBox] at hi)
    · simpa only [cellBox_eq_supportBox] using hsum
    · exact hB
    · intro r hr
      rw [sum_range_mayaPerturbation_eq_cumulativeDiscrepancy hx]
      exact abs_cumulativeDiscrepancy_le hx hsum _
  have hlin_eq : binaryReferenceLinear N rho x = binaryReferenceLinear μ.card rho x := by
    unfold binaryReferenceLinear
    rw [cellBox_eq_supportBox, cellBox_eq_supportBox]
    apply sum_supportBox_eq_of_le hNc
    intro i hi
    have hxi : x i = 0 := hx i hi
    rw [hxi, mul_zero]
  change |binaryReferenceLinear N rho x| ≤ 2 * B at hlin
  dsimp [B, S] at hlin
  rw [intervalEnergy_eq_of_le hNc hx, totalIntervalEnergy_eq_of_le hNc hx] at hlin
  rw [← hlin_eq]
  exact hlin

end LargestTypicalDegrees
