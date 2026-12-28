import GlobalScalarBounds

/-!
# Actual global `Q = O(t)` and height bootstrap

The basic energy inequality and global height are combined through the scalar
bootstrap.  The information level `Cinfo` is arbitrary positive; all constants
are explicit functions of it.
-/

noncomputable section

set_option maxHeartbeats 800000

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Information-level-dependent constant in the basic global energy bound. -/
noncomputable def actualBasicConstant (Cinfo : ℝ) : ℝ :=
  Cinfo + |8 / Real.pi ^ 2 * Real.log Real.pi| + 300 +
    2 * uniformFirstVariationBound + 2 * Real.log 2

/-- **Actual quadratic energy and height bootstrap.**  The condition `L ≤ t`
is the only large-scale numerical assumption. -/
theorem actual_energy_and_height_bootstrapped
    (μ : YoungDiagram) {N : ℕ} {Cinfo : ℝ} (hCinfo : 0 < Cinfo)
    (hcard : 0 < μ.card) (ht : 1 ≤ arcsineScale μ.card)
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw (arcsineScale μ.card)).radius ≤ N) (hNc : N ≤ μ.card)
    (hinfo : tableauInformation μ ≤ Cinfo * arcsineScale μ.card)
    (hLt : 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ)) ≤
      arcsineScale μ.card) :
    let t := arcsineScale μ.card
    let L := 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))
    let Q := totalIntervalEnergy μ.card (mayaPerturbation μ (smoothedArcsine t))
    let B := actualGlobalHeight μ N
    Q ≤ scalarEnergyBound (actualBasicConstant Cinfo) 2 * t ∧
      B ^ 2 ≤ scalarHeightBound (actualBasicConstant Cinfo) 2 * L * t ∧
      B ≤ √(scalarHeightBound (actualBasicConstant Cinfo) 2) * √L * √t := by
  dsimp only
  let t := arcsineScale μ.card
  let L := 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))
  let rho := smoothedArcsine t
  let x := mayaPerturbation μ rho
  let Q := totalIntervalEnergy μ.card x
  let B := actualGlobalHeight μ N
  let D := binaryReferenceDiagonal μ.card rho
  let lin := binaryReferenceLinear μ.card rho x
  let S := intervalEnergy μ.card 1 x + Q
  let c0 := actualBasicConstant Cinfo
  have ht0 : 0 < t := by dsimp [t]; linarith
  have ht1 : 1 ≤ t := ht
  change tableauInformation μ ≤ Cinfo * t at hinfo
  change L ≤ t at hLt
  have hL1 : 1 ≤ L := by
    dsimp [L]
    have hn : (1 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * N + 1 by omega)
    have harg : 1 ≤ Real.pi * ((2 * N + 1 : ℕ) : ℝ) := by
      nlinarith [Real.pi_gt_three]
    have := Real.log_nonneg harg
    linarith
  have hL : 0 ≤ L := by linarith
  have hQ : 0 ≤ Q := totalIntervalEnergy_nonneg μ.card x
  have hB : 0 ≤ B := actualGlobalHeight_nonneg μ N
  have hS : 0 ≤ S := add_nonneg (intervalEnergy_nonneg μ.card 1 x) hQ
  have hbox : (arcsineRoundedLaw t).radius ≤ μ.card := hN.trans hNc
  have hlog2t : Real.log (2 * t) ≤ 2 * t := by
    have H := Real.log_le_sub_one_of_pos (show 0 < 2 * t by positivity)
    linarith
  have hlogt : Real.log t ≤ t := by
    have H := Real.log_le_sub_one_of_pos ht0
    linarith
  have hlogcard : Real.log (μ.card : ℝ) = 2 * Real.log t := by
    dsimp [t, arcsineScale]
    rw [Real.log_sqrt (Nat.cast_nonneg μ.card)]
    ring
  have hlog2pi : Real.log (2 * Real.pi) ≤ 8 :=
    (le_abs_self _).trans abs_log_two_pi_le_eight
  have hlog2 : Real.log 2 ≤ 1 := by
    have H := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    linarith
  have hcard1 : (1 : ℝ) ≤ (μ.card : ℝ) := by exact_mod_cast hcard
  have hinv : 1 / (12 * (μ.card : ℝ)) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    nlinarith
  have hbase := actual_totalIntervalEnergy_le_basic μ hcard ht hrow hcol hN hNc
  change Q ≤ tableauInformation μ - 8 * t / Real.pi ^ 2 * Real.log Real.pi +
    (209 + 9 * Real.log (2 * t)) +
    (Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
      1 / (12 * (μ.card : ℝ))) + Real.log 2 +
    (2 * uniformFirstVariationBound + 2 * Real.log 2) * B at hbase
  have hb0term : -(8 * t / Real.pi ^ 2 * Real.log Real.pi) ≤
      |8 / Real.pi ^ 2 * Real.log Real.pi| * t := by
    have h := mul_le_mul_of_nonneg_right
      (neg_le_abs (8 / Real.pi ^ 2 * Real.log Real.pi)) ht0.le
    calc
      _ = (-(8 / Real.pi ^ 2 * Real.log Real.pi)) * t := by ring
      _ ≤ _ := h
  have hc0 : 0 < c0 := by
    dsimp [c0, actualBasicConstant]
    have hF := uniformFirstVariationBound_nonneg
    positivity
  have hQbasic : Q ≤ c0 * (t + L + B) := by
    have hF := uniformFirstVariationBound_nonneg
    have hlog20 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hnum : (209 + 9 * Real.log (2 * t)) +
        (Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
          1 / (12 * (μ.card : ℝ))) + Real.log 2 ≤ 19 * t + 215 := by
      nlinarith
    have hnum300 : 19 * t + 215 ≤ 300 * (t + L) := by
      nlinarith
    have hcoarse : Q ≤ Cinfo * t + |8 / Real.pi ^ 2 * Real.log Real.pi| * t +
        300 * (t + L) + (2 * uniformFirstVariationBound + 2 * Real.log 2) * B := by
      nlinarith [hbase, hinfo, hb0term, hnum, hnum300]
    have htLB : t ≤ t + L + B := by linarith
    have hC := mul_le_mul_of_nonneg_left htLB hCinfo.le
    have hb := mul_le_mul_of_nonneg_left htLB
      (abs_nonneg (8 / Real.pi ^ 2 * Real.log Real.pi))
    have hcoef : 0 ≤ 2 * uniformFirstVariationBound + 2 * Real.log 2 := by positivity
    have hBcoef := mul_le_mul_of_nonneg_left (show B ≤ t + L + B by linarith) hcoef
    have h300 : 300 * (t + L) ≤ 300 * (t + L + B) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    have halloc : Cinfo * t + |8 / Real.pi ^ 2 * Real.log Real.pi| * t +
        300 * (t + L) + (2 * uniformFirstVariationBound + 2 * Real.log 2) * B ≤
        c0 * (t + L + B) := by
      dsimp [c0, actualBasicConstant]
      nlinarith
    exact hcoarse.trans halloc
  have hlin : |lin| ≤ 2 * B := by
    exact abs_binaryReferenceLinear_arcsine_le_globalHeight ht0 μ hrow hcol hN hNc
  have hD : D ≤ 8 * t / Real.pi ^ 2 + 1 := by
    have H := abs_binaryReferenceDiagonal_arcsine_sub_main_le_one_of_radius ht0 hbox
    have h := (abs_le.mp H).2
    dsimp [D]
    linarith
  have heta : ∀ i, (eta μ i : ℝ) = 0 ∨ (eta μ i : ℝ) = 1 := by
    intro i
    rcases eta_eq_zero_or_one μ i with hi | hi <;> simp [hi]
  have hcenter := sum_sq_sub_eq_binaryReference μ.card rho (fun i => (eta μ i : ℝ)) heta
  change (∑ i ∈ cellBox μ.card, x i ^ 2) = D + lin at hcenter
  have hE1 : intervalEnergy μ.card 1 x = D + lin := by
    rw [intervalEnergy_one]
    rw [cellBox_eq_supportBox] at hcenter
    exact hcenter
  have hSbound : S ≤ 2 * t + Q + 2 * B := by
    have hpi8 : 8 / Real.pi ^ 2 ≤ 1 := by
      apply (div_le_one (by positivity)).2
      nlinarith [Real.pi_gt_three]
    have hmul := mul_le_mul_of_nonneg_right hpi8 ht0.le
    have hlin' := (le_abs_self lin).trans hlin
    have hD' : D ≤ t + 1 := by
      calc
        D ≤ 8 * t / Real.pi ^ 2 + 1 := hD
        _ = 8 / Real.pi ^ 2 * t + 1 := by ring
        _ ≤ t + 1 := by linarith [hmul]
    dsimp [S]
    rw [hE1]
    nlinarith [hD', hlin']
  have hBsq : B ^ 2 = (Real.pi⁻¹) ^ 2 * S * L := by
    dsimp [B, actualGlobalHeight]
    change (Real.pi⁻¹ * √S * √L) ^ 2 = _
    rw [mul_pow, mul_pow, Real.sq_sqrt hS, Real.sq_sqrt hL]
  have hpiInv : (Real.pi⁻¹) ^ 2 ≤ 1 := by
    rw [inv_pow]
    have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    exact inv_le_one_of_one_le₀ hpi
  have hBS : B ^ 2 ≤ S * L := by
    rw [hBsq]
    have hmul := mul_le_mul_of_nonneg_right hpiInv (mul_nonneg hS hL)
    nlinarith
  have hSL : S * L ≤ (2 * t + Q + 2 * B) * L :=
    mul_le_mul_of_nonneg_right hSbound hL
  have hB2 : B ^ 2 ≤ 2 * L * (t + Q + B) := by
    calc
      B ^ 2 ≤ S * L := hBS
      _ ≤ (2 * t + Q + 2 * B) * L := hSL
      _ ≤ 2 * L * (t + Q + B) := by
        have hLQ := mul_nonneg hL hQ
        have heq : 2 * L * (t + Q + B) = (2 * t + Q + 2 * B) * L + L * Q := by ring
        rw [heq]
        exact le_add_of_nonneg_right hLQ
  have H := energy_and_height_of_self_bounds ht1 hL1 hLt hQ hB hc0
    (by norm_num : (0 : ℝ) < 2) hQbasic hB2
  have hK0 : 0 < scalarHeightBound c0 2 := by
    unfold scalarHeightBound scalarEnergyBound
    positivity
  have hBsqrt : B ≤ √(scalarHeightBound c0 2) * √L * √t := by
    have hs := Real.sqrt_le_sqrt H.2
    rw [Real.sqrt_sq hB] at hs
    rw [show scalarHeightBound c0 2 * L * t = scalarHeightBound c0 2 * (L * t) by ring,
      Real.sqrt_mul hK0.le, Real.sqrt_mul hL] at hs
    simpa only [mul_assoc] using hs
  exact ⟨H.1, H.2, hBsqrt⟩

end LargestTypicalDegrees
