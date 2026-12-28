/-
The numerical half-window inequality with the actual good-event bad mass.
-/
import PaperReferenceBounds

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.Poissonized
open LargestTypicalDegrees.PlancherelMaya

local instance instHalfWindowAllYoungDiagramsMeasurableSpace :
    MeasurableSpace AllYoungDiagrams := ⊤
local instance instHalfWindowAllYoungDiagramsDiscreteMeasurableSpace :
    DiscreteMeasurableSpace AllYoungDiagrams := ⟨fun _s => trivial⟩

/-- Coefficient under the square root in the second-moment transfer estimate. -/
noncomputable def paperSecondMomentConst : ℝ :=
  2 * (1600 + paperClippedBoundConst ^ 2)

/-- The transfer error is at most this constant divided by `t*sqrt t`. -/
noncomputable def paperTransferConst (C : ℝ) : ℝ :=
  8 * Real.sqrt paperSecondMomentConst * Real.sqrt C

/-- Explicit sufficient threshold for the paper half-window assembly. -/
noncomputable def paperHalfWindowThreshold (meanConst goodConst : ℝ) : ℝ :=
  max 48 (max ((paperTransferConst goodConst + 1) ^ 2)
    (Real.exp (meanConst + 2 * paperGoodEventErrorConst + 1)))

lemma paperSecondMomentConst_nonneg : 0 ≤ paperSecondMomentConst := by
  unfold paperSecondMomentConst
  have h := paperClippedBoundConst_nonneg
  positivity

lemma paperTransferConst_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ paperTransferConst C := by
  unfold paperTransferConst
  have h := paperSecondMomentConst_nonneg
  positivity

lemma fortyEight_le_paperHalfWindowThreshold (meanConst goodConst : ℝ) :
    48 ≤ paperHalfWindowThreshold meanConst goodConst := by
  exact le_max_left _ _

/-- Transfer-error estimate with the actual ranked-good-event complement mass. -/
theorem energyMeanTransferError_paperScale_le
    (t : ℝ≥0) (ht : 48 ≤ (t : ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (hbad : (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
      (RankedGoodEvent (t : ℝ)
        (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance))ᶜ ≤
      C / (t : ℝ) ^ 10) :
    energyMeanTransferError t (clippedReferenceBound (t : ℝ) (paperLagCutoff (t : ℝ))
      (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance)) 0
      ((poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
        (RankedGoodEvent (t : ℝ)
          (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance))ᶜ) ≤
      paperTransferConst C / ((t : ℝ) * Real.sqrt (t : ℝ)) := by
  let B := clippedReferenceBound (t : ℝ) (paperLagCutoff (t : ℝ))
    (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance)
  let b := (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
    (RankedGoodEvent (t : ℝ)
      (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance))ᶜ
  let l := Real.log (t : ℝ)
  let S := paperSecondMomentConst
  let P := paperTransferConst C
  have ht0 : 0 < (t : ℝ) := by linarith
  have ht1 : 1 ≤ (t : ℝ) := by linarith
  have hl : 1 ≤ l := by
    have H := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (by linarith : 3 ≤ (t : ℝ)))
    simpa only [Real.log_exp, l] using H
  have hJ1 := one_le_paperLagCutoff ht1
  have hlogJ0 : 0 ≤ Real.log (paperLagCutoff (t : ℝ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hJ1)
  have hB0 : 0 ≤ B := by
    dsimp [B, clippedReferenceBound]
    positivity
  have hB := clippedReferenceBound_paperScale_le ht
  change B ≤ paperClippedBoundConst * (t : ℝ) * l ^ 3 at hB
  have hBsq : B ^ 2 ≤ paperClippedBoundConst ^ 2 * (t : ℝ) ^ 4 * l ^ 6 := by
    have h := pow_le_pow_left₀ hB0 hB 2
    have ht24 : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 4 := pow_le_pow_right₀ ht1 (by norm_num)
    have htmul := mul_le_mul_of_nonneg_left ht24 (sq_nonneg paperClippedBoundConst)
    have htmul' := mul_le_mul_of_nonneg_right htmul (by positivity : 0 ≤ l ^ 6)
    nlinarith
  have hl6 : l ^ 2 ≤ l ^ 6 := by
    have h1 : l ≤ l ^ 3 := by nlinarith [sq_nonneg l]
    have h := mul_le_mul h1 h1 (by positivity) (by positivity)
    nlinarith
  have hS : 0 ≤ S := paperSecondMomentConst_nonneg
  have hinside : 2 * (1600 * (t : ℝ) ^ 4 * l ^ 2 + B ^ 2) ≤
      S * (t : ℝ) ^ 4 * l ^ 6 := by
    have hterm : 1600 * (t : ℝ) ^ 4 * l ^ 2 ≤ 1600 * (t : ℝ) ^ 4 * l ^ 6 := by
      apply mul_le_mul_of_nonneg_left hl6
      positivity
    dsimp [S, paperSecondMomentConst]
    nlinarith
  have hsqrt1 : (2 * (1600 * (t : ℝ) ^ 4 * l ^ 2 + B ^ 2)) ^ (1 / 2 : ℝ) ≤
      Real.sqrt S * (t : ℝ) ^ 2 * l ^ 3 := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have hs : (Real.sqrt S * (t : ℝ) ^ 2 * l ^ 3) ^ 2 =
        S * (t : ℝ) ^ 4 * l ^ 6 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hS]
      ring
    rw [hs]
    exact hinside
  have hb0 : 0 ≤ b := measureReal_nonneg
  have hsqrt2 : b ^ (1 / 2 : ℝ) ≤ Real.sqrt C / (t : ℝ) ^ 5 := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have hs : (Real.sqrt C / (t : ℝ) ^ 5) ^ 2 = C / (t : ℝ) ^ 10 := by
      rw [div_pow, Real.sq_sqrt hC]
      ring
    rw [hs]
    exact hbad
  have hprod : (2 * (1600 * (t : ℝ) ^ 4 * l ^ 2 + B ^ 2)) ^ (1 / 2 : ℝ) *
      b ^ (1 / 2 : ℝ) ≤
      (Real.sqrt S * (t : ℝ) ^ 2 * l ^ 3) * (Real.sqrt C / (t : ℝ) ^ 5) := by
    exact mul_le_mul hsqrt1 hsqrt2 (Real.rpow_nonneg hb0 _) (by positivity)
  have hlogsqrt : l ≤ 2 * Real.sqrt (t : ℝ) := by
    have h := Real.log_le_rpow_div (x := (t : ℝ)) (ε := (1 / 2 : ℝ)) ht0.le (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    norm_num [div_eq_mul_inv] at h
    simpa only [l, mul_comm] using h
  have hlogcube : l ^ 3 ≤ 8 * (Real.sqrt (t : ℝ)) ^ 3 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ l) hlogsqrt 3
    nlinarith [sq_nonneg (Real.sqrt (t : ℝ))]
  have hprod2 : (Real.sqrt S * (t : ℝ) ^ 2 * l ^ 3) * (Real.sqrt C / (t : ℝ) ^ 5) ≤
      (Real.sqrt S * (t : ℝ) ^ 2 * (8 * (Real.sqrt (t : ℝ)) ^ 3)) *
        (Real.sqrt C / (t : ℝ) ^ 5) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ Real.sqrt C / (t : ℝ) ^ 5)
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ Real.sqrt S * (t : ℝ) ^ 2)
    exact hlogcube
  have hsqrtcube : (Real.sqrt (t : ℝ)) ^ 3 = (t : ℝ) * Real.sqrt (t : ℝ) := by
    rw [show 3 = 2 + 1 by norm_num, pow_add, pow_one, Real.sq_sqrt ht0.le]
  have hfinal : (Real.sqrt S * (t : ℝ) ^ 2 * (8 * (Real.sqrt (t : ℝ)) ^ 3)) *
      (Real.sqrt C / (t : ℝ) ^ 5) = P / ((t : ℝ) * Real.sqrt (t : ℝ)) := by
    dsimp [P, paperTransferConst, S]
    rw [hsqrtcube]
    field_simp [ht0.ne', (Real.sqrt_pos.2 ht0).ne']
    rw [Real.sq_sqrt ht0.le]
  simp only [energyMeanTransferError, abs_zero, add_zero]
  change (2 * (1600 * (t : ℝ) ^ 4 * l ^ 2 + B ^ 2)) ^ (1 / 2 : ℝ) *
    b ^ (1 / 2 : ℝ) ≤ P / ((t : ℝ) * Real.sqrt (t : ℝ))
  exact hprod.trans (hprod2.trans_eq hfinal)

lemma paperTransferConst_le_mul_sqrt {meanConst C : ℝ} (hC : 0 ≤ C)
    {t : ℝ} (ht : paperHalfWindowThreshold meanConst C ≤ t) :
    paperTransferConst C ≤ t * Real.sqrt t := by
  let P := paperTransferConst C
  have hP : 0 ≤ P := paperTransferConst_nonneg hC
  have ht48 : 48 ≤ t := (fortyEight_le_paperHalfWindowThreshold meanConst C).trans ht
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hsq : (P + 1) ^ 2 ≤ t := by
    apply le_trans _ ht
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by positivity : 0 ≤ P + 1)] at hs
  have htsqrt : 1 ≤ Real.sqrt t := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_le_sqrt ht1
  have hmul : Real.sqrt t ≤ t * Real.sqrt t := by
    have h := mul_le_mul_of_nonneg_right ht1 (Real.sqrt_nonneg t)
    simpa using h
  exact (show P ≤ Real.sqrt t by linarith).trans hmul

lemma paperMeanLogCoeff_le_log {meanConst C : ℝ} {t : ℝ}
    (ht : paperHalfWindowThreshold meanConst C ≤ t) :
    meanConst + 2 * paperGoodEventErrorConst + 1 ≤ Real.log t := by
  have ht48 : 48 ≤ t := (fortyEight_le_paperHalfWindowThreshold meanConst C).trans ht
  have ht0 : 0 < t := by linarith
  apply (Real.le_log_iff_exp_le ht0).2
  apply le_trans _ ht
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- **The numerical half-window inequality.**  The mean constant is kept as an
explicit parameter; no mean asymptotic is asserted here. -/
theorem paper_halfWindow_scale
    (t : ℝ≥0) {meanConst C : ℝ} (hmeanConst : 0 ≤ meanConst) (hC : 0 ≤ C)
    (ht : paperHalfWindowThreshold meanConst C ≤ (t : ℝ))
    (hbad : (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
      (RankedGoodEvent (t : ℝ)
        (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance))ᶜ ≤
      C / (t : ℝ) ^ 10) :
    meanConst * (Real.log (t : ℝ)) ^ 2 +
        2 * goodEventLogError (t : ℝ) (paperLagCutoff (t : ℝ))
          (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance) +
      energyMeanTransferError t (clippedReferenceBound (t : ℝ) (paperLagCutoff (t : ℝ))
        (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance)) 0
        ((poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
          (RankedGoodEvent (t : ℝ)
            (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance))ᶜ) ≤
      Real.sqrt (t : ℝ) * Real.log ((t : ℝ) + 2) ^ 3 := by
  let l := Real.log (t : ℝ)
  let l₂ := Real.log ((t : ℝ) + 2)
  let δ := goodEventLogError (t : ℝ) (paperLagCutoff (t : ℝ))
    (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance)
  let E := energyMeanTransferError t (clippedReferenceBound (t : ℝ) (paperLagCutoff (t : ℝ))
    (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance)) 0
    ((poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
      (RankedGoodEvent (t : ℝ)
        (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance))ᶜ)
  have ht48 : 48 ≤ (t : ℝ) := (fortyEight_le_paperHalfWindowThreshold meanConst C).trans ht
  have ht1 : 1 ≤ (t : ℝ) := by linarith
  have ht0 : 0 < (t : ℝ) := by linarith
  have hl : 1 ≤ l := by
    have H := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (by linarith : 3 ≤ (t : ℝ)))
    simpa only [Real.log_exp, l] using H
  have hsqrt : 1 ≤ Real.sqrt (t : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_le_sqrt ht1
  have hδ := goodEventLogError_paperScale_le ht48
  change δ ≤ paperGoodEventErrorConst * Real.sqrt (t : ℝ) * l ^ 2 at hδ
  have hE := energyMeanTransferError_paperScale_le t ht48 hC hbad
  change E ≤ paperTransferConst C / ((t : ℝ) * Real.sqrt (t : ℝ)) at hE
  have hden := paperTransferConst_le_mul_sqrt hC ht
  have hE1 : E ≤ 1 := by
    apply hE.trans
    exact (div_le_one (by positivity : 0 < (t : ℝ) * Real.sqrt (t : ℝ))).2 hden
  have hcoef := paperMeanLogCoeff_le_log (meanConst := meanConst) (C := C) ht
  change meanConst + 2 * paperGoodEventErrorConst + 1 ≤ l at hcoef
  have hlog : l ≤ l₂ := Real.log_le_log ht0 (by linarith)
  have hM : meanConst * l ^ 2 ≤ meanConst * Real.sqrt (t : ℝ) * l ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hsqrt hmeanConst
    nlinarith
  have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ hl
  have hunit : 1 ≤ Real.sqrt (t : ℝ) * l ^ 2 := by
    calc
      (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ Real.sqrt (t : ℝ) * 1 := mul_le_mul_of_nonneg_right hsqrt (by norm_num)
      _ ≤ Real.sqrt (t : ℝ) * l ^ 2 :=
        mul_le_mul_of_nonneg_left hl2 (Real.sqrt_nonneg _)
  have hmain : meanConst * l ^ 2 + 2 * δ + E ≤
      (meanConst + 2 * paperGoodEventErrorConst + 1) * Real.sqrt (t : ℝ) * l ^ 2 := by
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hcoef
    (by positivity : 0 ≤ Real.sqrt (t : ℝ) * l ^ 2)
  have hlogcube : l ^ 3 ≤ l₂ ^ 3 := pow_le_pow_left₀ (by positivity : 0 ≤ l) hlog 3
  change meanConst * l ^ 2 + 2 * δ + E ≤ Real.sqrt (t : ℝ) * l₂ ^ 3
  calc
    meanConst * l ^ 2 + 2 * δ + E ≤
        (meanConst + 2 * paperGoodEventErrorConst + 1) * Real.sqrt (t : ℝ) * l ^ 2 := hmain
    _ ≤ l * (Real.sqrt (t : ℝ) * l ^ 2) := by nlinarith [hmul]
    _ = Real.sqrt (t : ℝ) * l ^ 3 := by ring
    _ ≤ Real.sqrt (t : ℝ) * l₂ ^ 3 :=
      mul_le_mul_of_nonneg_left hlogcube (Real.sqrt_nonneg _)

end LargestTypicalDegrees.Concentration
