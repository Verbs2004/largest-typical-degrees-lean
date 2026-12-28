/-
Explicit summable-scale bound for the Plancherel all-interval bad event.

At height `128 * (1 + crossing constant) * log t`, the exact Bernstein
exponent is at least `16 * log t`.  The polynomial union factor is at most
`t^4`, giving a `2 / t^12` bound.
-/
import GoodEventCutoffBounds

noncomputable section

open scoped BigOperators Topology NNReal ENNReal Classical
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.PlancherelMaya

local instance instWindowScaleAllYoungDiagramsMeasurableSpace :
    MeasurableSpace AllYoungDiagrams := ⊤
local instance instWindowScaleAllYoungDiagramsDiscreteMeasurableSpace :
    DiscreteMeasurableSpace AllYoungDiagrams := ⟨fun _s => trivial⟩

lemma besselArbitraryCrossingConst_nonneg : 0 ≤ besselArbitraryCrossingConst := by
  have hiC : 0 ≤ besselIntervalCrossingConst := by
    dsimp [besselIntervalCrossingConst, besselKernelDiagonalConst,
      besselKernelCrossConst]
    positivity
  have hg : 0 < farTailGeom := farTailGeom_pos
  dsimp [besselArbitraryCrossingConst, besselArbitraryExteriorConst]
  positivity

/-- A non-optimized height giving exponent at least `16 log t`. -/
noncomputable def goodEventBernsteinHeight (t : ℝ) : ℝ :=
  128 * (1 + besselArbitraryCrossingConst) * Real.log t

lemma goodEventBernsteinHeight_nonneg {t : ℝ} (ht : 3 ≤ t) :
    0 ≤ goodEventBernsteinHeight t := by
  have hC := besselArbitraryCrossingConst_nonneg
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  unfold goodEventBernsteinHeight
  positivity

lemma sixteen_mul_log_le_goodEventBernsteinExponent {t : ℝ} (ht : 27 ≤ t) :
    16 * Real.log t ≤ (goodEventBernsteinHeight t) ^ 2 /
      (2 * (2 * besselArbitraryCrossingConst *
        (1 + Real.log (((2 * goodEventRadius t + 1 : ℕ) : ℝ) + 1)) +
          goodEventBernsteinHeight t)) := by
  let C := besselArbitraryCrossingConst
  let c := 128 * (1 + C)
  let l := Real.log t
  let L : ℝ := ((2 * goodEventRadius t + 1 : ℕ) : ℝ) + 1
  let D := 2 * (2 * C * (1 + Real.log L) + c * l)
  have hC : 0 ≤ C := besselArbitraryCrossingConst_nonneg
  have hc : 0 < c := by dsimp [c]; positivity
  have hl : 1 ≤ l := by
    have H := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (by linarith : (3 : ℝ) ≤ t))
    simpa only [Real.log_exp, l] using H
  have hl0 : 0 < l := by linarith
  have hL : Real.log L ≤ 4 * l := by
    exact log_goodEventIntervalLength_add_one_le ht
  have hL0 : 0 ≤ Real.log L := by
    apply Real.log_nonneg
    dsimp [L]
    have hnat : (0 : ℝ) ≤ ((2 * goodEventRadius t + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hDpos : 0 < D := by
    dsimp [D]
    positivity
  have hDle : D ≤ (20 * C + 2 * c) * l := by
    dsimp [D]
    have h1 : 2 * C * (1 + Real.log L) ≤ (10 * C) * l := by
      have h2 : 1 + Real.log L ≤ 5 * l := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * C)
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
    dsimp [c] at *
    nlinarith
  have hcineq : 16 * (20 * C + 2 * c) ≤ c ^ 2 := by
    dsimp [c]
    nlinarith [sq_nonneg C]
  change 16 * l ≤ (c * l) ^ 2 / D
  apply (le_div_iff₀ hDpos).2
  have hmul := mul_le_mul_of_nonneg_left hDle (by positivity : 0 ≤ 16 * l)
  have hsq : (16 * l) * ((20 * C + 2 * c) * l) ≤ (c * l) ^ 2 := by
    have hcoef := mul_le_mul_of_nonneg_right hcineq (sq_nonneg l)
    nlinarith
  exact hmul.trans hsq

lemma exp_neg_goodEventBernsteinExponent_le {t : ℝ} (ht : 27 ≤ t) :
    Real.exp (-(goodEventBernsteinHeight t) ^ 2 /
      (2 * (2 * besselArbitraryCrossingConst *
        (1 + Real.log (((2 * goodEventRadius t + 1 : ℕ) : ℝ) + 1)) +
          goodEventBernsteinHeight t))) ≤ 1 / t ^ 16 := by
  have ht0 : 0 < t := by linarith
  have hexp : Real.exp (-16 * Real.log t) = 1 / t ^ 16 := by
    rw [show -16 * Real.log t = -((16 : ℕ) * Real.log t) by norm_num,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log ht0]
    simp [one_div]
  rw [← hexp]
  apply Real.exp_le_exp.mpr
  simpa only [neg_div, neg_mul] using
    neg_le_neg (sixteen_mul_log_le_goodEventBernsteinExponent ht)

/-- **The actual Plancherel window-bad mass is at most `2/t^12`.** -/
theorem measureReal_mayaWindowBadAt_goodHeight_le (t : ℝ≥0) (ht : 27 ≤ (t : ℝ)) :
    (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
      (MayaWindowBadAt (t : ℝ) (goodEventRadius (t : ℝ))
        (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance)) ≤
      2 / (t : ℝ) ^ 12 := by
  have hr := goodEventBernsteinHeight_nonneg (by linarith : (3 : ℝ) ≤ (t : ℝ))
  have hbase := measureReal_mayaWindowBadAt_le t ht (goodEventRadius (t : ℝ)) hr
  have hL := goodEventIntervalLength_add_one_le_sq ht
  have hL0 : (0 : ℝ) ≤ ((2 * goodEventRadius (t : ℝ) + 1 : ℕ) : ℝ) := by positivity
  have hprod : (((2 * goodEventRadius (t : ℝ) + 1) *
      ((2 * goodEventRadius (t : ℝ) + 1) + 1) : ℕ) : ℝ) ≤ (t : ℝ) ^ 4 := by
    have hB0 : (0 : ℝ) ≤ (((2 * goodEventRadius (t : ℝ) + 1) + 1 : ℕ) : ℝ) := by
      positivity
    have hA : ((2 * goodEventRadius (t : ℝ) + 1 : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 := by
      have hAB : ((2 * goodEventRadius (t : ℝ) + 1 : ℕ) : ℝ) ≤
          (((2 * goodEventRadius (t : ℝ) + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * goodEventRadius (t : ℝ) + 1 ≤
          (2 * goodEventRadius (t : ℝ) + 1) + 1 by omega)
      exact hAB.trans hL
    push_cast at hA hL hB0 ⊢
    calc
      (2 * (goodEventRadius (t : ℝ) : ℝ) + 1) *
          (2 * (goodEventRadius (t : ℝ) : ℝ) + 1 + 1) ≤
        (t : ℝ) ^ 2 * (t : ℝ) ^ 2 := mul_le_mul hA hL hB0 (sq_nonneg _)
      _ = (t : ℝ) ^ 4 := by ring
  have hexp := exp_neg_goodEventBernsteinExponent_le ht
  have ht0 : 0 < (t : ℝ) := by linarith
  apply hbase.trans
  calc
    (((2 * goodEventRadius (t : ℝ) + 1) * ((2 * goodEventRadius (t : ℝ) + 1) + 1) : ℕ) : ℝ) *
        (2 * Real.exp (-(goodEventBernsteinHeight (t : ℝ)) ^ 2 /
          (2 * (2 * besselArbitraryCrossingConst *
            (1 + Real.log (((2 * goodEventRadius (t : ℝ) + 1 : ℕ) : ℝ) + 1)) +
              goodEventBernsteinHeight (t : ℝ))))) ≤
      (t : ℝ) ^ 4 * (2 * (1 / (t : ℝ) ^ 16)) := by
        apply mul_le_mul hprod _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ = 2 / (t : ℝ) ^ 12 := by
      field_simp

/-- Weakening the twelfth-power bound to the paper's tenth-power scale. -/
theorem measureReal_mayaWindowBadAt_goodHeight_le_ten (t : ℝ≥0)
    (ht : 27 ≤ (t : ℝ)) :
    (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
      (MayaWindowBadAt (t : ℝ) (goodEventRadius (t : ℝ))
        (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance)) ≤
      2 / (t : ℝ) ^ 10 := by
  apply (measureReal_mayaWindowBadAt_goodHeight_le t ht).trans
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by linarith
  have hpow : (t : ℝ) ^ 10 ≤ (t : ℝ) ^ 12 := pow_le_pow_right₀ ht1 (by omega)
  have hpos : 0 < (t : ℝ) ^ 10 := by positivity
  have hpos' : 0 < (t : ℝ) ^ 12 := by positivity
  apply (div_le_div_iff₀ hpos' hpos).2
  nlinarith

end LargestTypicalDegrees.Concentration
