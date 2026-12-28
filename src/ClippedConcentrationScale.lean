/-
Numerical paper-scale estimate for actual clipped concentration.
-/
import ClippedBooleanConcentration

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.Poissonized
open LargestTypicalDegrees.PlancherelMaya
open LargestTypicalDegrees.Concentration.Phase6

local instance instClippedScaleAllYoungDiagramsMeasurableSpace :
    MeasurableSpace AllYoungDiagrams := ⊤
local instance instClippedScaleAllYoungDiagramsDiscreteMeasurableSpace :
    DiscreteMeasurableSpace AllYoungDiagrams := ⟨fun _s => trivial⟩

/-- Truncating at `ceil sqrt t` makes the lag-tail error fit the half window. -/
noncomputable def paperLagCutoff (t : ℝ) : ℕ := ⌈Real.sqrt t⌉₊

/-- A uniform coefficient for the good-event height at logarithmic scale. -/
noncomputable def paperClipHeightConst : ℝ :=
  128 * (1 + besselArbitraryCrossingConst) + besselArcsineCenteringAllowance

/-- A uniform coefficient for the one-jump bound at the paper lag cutoff. -/
noncomputable def paperOneJumpLogConst : ℝ := 4 * (2 * paperClipHeightConst + 1)

/-- The explicit Bernstein denominator coefficient (`64 * 29`). -/
noncomputable def paperConcentrationLogConst : ℝ :=
  1856 * paperOneJumpLogConst ^ 2

lemma paperClipHeightConst_pos : 0 < paperClipHeightConst := by
  unfold paperClipHeightConst
  have hC := besselArbitraryCrossingConst_nonneg
  have hA := besselArcsineCenteringAllowance_pos
  positivity

lemma paperOneJumpLogConst_pos : 0 < paperOneJumpLogConst := by
  unfold paperOneJumpLogConst
  have h := paperClipHeightConst_pos
  positivity

lemma four_le_paperOneJumpLogConst : 4 ≤ paperOneJumpLogConst := by
  unfold paperOneJumpLogConst
  have h := paperClipHeightConst_pos
  linarith

lemma paperConcentrationLogConst_pos : 0 < paperConcentrationLogConst := by
  unfold paperConcentrationLogConst
  have h := paperOneJumpLogConst_pos
  positivity

lemma one_le_paperLagCutoff {t : ℝ} (ht : 1 ≤ t) : 1 ≤ paperLagCutoff t := by
  have hs : 1 ≤ Real.sqrt t := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_le_sqrt ht
  have hceil := Nat.le_ceil (Real.sqrt t)
  have hreal : (1 : ℝ) ≤ (paperLagCutoff t : ℝ) := hs.trans hceil
  exact_mod_cast hreal

lemma paperLagCutoff_le_two_mul {t : ℝ} (ht : 1 ≤ t) :
    (paperLagCutoff t : ℝ) ≤ 2 * t := by
  have hceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg t)
  have hs : Real.sqrt t ≤ t := by
    apply (Real.sqrt_le_iff).2
    constructor <;> nlinarith
  change (paperLagCutoff t : ℝ) < Real.sqrt t + 1 at hceil
  linarith

lemma paperLagCutoff_le_self {t : ℝ} (ht : 4 ≤ t) :
    (paperLagCutoff t : ℝ) ≤ t := by
  have hceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg t)
  have hs : Real.sqrt t ≤ t / 2 := by
    apply (Real.sqrt_le_iff).2
    constructor <;> nlinarith
  change (paperLagCutoff t : ℝ) < Real.sqrt t + 1 at hceil
  linarith

lemma card_clippedSiteWindow (N J : ℕ) :
    (clippedSiteWindow N J).card = 2 * N + 2 * J + 1 := by
  simp [clippedSiteWindow, Int.card_Icc]
  omega

/-- Linear trace bound at the explicit paper site box. -/
theorem totalCountMean_paperSiteWindow_le {t : ℝ} (ht : 4 ≤ t) (x : ℝ) :
    totalCountMean (besselWindowPMF
      (clippedSiteWindow (goodEventRadius t) (paperLagCutoff t)) x) ≤ 29 * t := by
  have hN := goodEventRadius_le_twelve_mul (by linarith : 3 ≤ t)
  have hJ := paperLagCutoff_le_two_mul (by linarith : 1 ≤ t)
  have hcard := totalCountMean_besselWindow_le_card
    (clippedSiteWindow (goodEventRadius t) (paperLagCutoff t)) x
  rw [card_clippedSiteWindow] at hcard
  push_cast at hcard
  linarith

/-- Logarithmic upper bound for the actual good-event height. -/
theorem paperHeight_le_log {t : ℝ} (ht : 3 ≤ t) :
    goodEventBernsteinHeight t + besselArcsineCenteringAllowance ≤
      paperClipHeightConst * Real.log t := by
  have hC := besselArbitraryCrossingConst_nonneg
  have hA := besselArcsineCenteringAllowance_pos.le
  have hl : 1 ≤ Real.log t := by
    have H := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans ht)
    simpa using H
  have hAl : besselArcsineCenteringAllowance ≤
      besselArcsineCenteringAllowance * Real.log t := by
    nlinarith
  unfold goodEventBernsteinHeight paperClipHeightConst
  linarith

/-- Logarithmic-square upper bound for the one-jump constant at `paperLagCutoff`. -/
theorem paperOneJump_le_log_sq {t : ℝ} (ht : 4 ≤ t) :
    2 * (2 * (goodEventBernsteinHeight t + besselArcsineCenteringAllowance) + 1) *
        (1 + Real.log (paperLagCutoff t : ℝ)) ≤
      paperOneJumpLogConst * (Real.log t) ^ 2 := by
  have hR := paperHeight_le_log (by linarith : 3 ≤ t)
  have hR0 : 0 ≤ goodEventBernsteinHeight t + besselArcsineCenteringAllowance :=
    add_nonneg (goodEventBernsteinHeight_nonneg (by linarith))
      besselArcsineCenteringAllowance_pos.le
  have hJ1 := one_le_paperLagCutoff (by linarith : 1 ≤ t)
  have hJt := paperLagCutoff_le_self ht
  have hJpos : (0 : ℝ) < (paperLagCutoff t : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hJ1)
  have hlogJ0 : 0 ≤ Real.log (paperLagCutoff t : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hJ1)
  have hlogJ : Real.log (paperLagCutoff t : ℝ) ≤ Real.log t :=
    Real.log_le_log hJpos hJt
  have hl : 1 ≤ Real.log t := by
    have H := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (by linarith : 3 ≤ t))
    simpa using H
  have hc := paperClipHeightConst_pos.le
  have hfac1 : 2 * (goodEventBernsteinHeight t + besselArcsineCenteringAllowance) + 1 ≤
      (2 * paperClipHeightConst + 1) * Real.log t := by
    have hmul := mul_le_mul_of_nonneg_right hR (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  have hfac2 : 1 + Real.log (paperLagCutoff t : ℝ) ≤ 2 * Real.log t := by linarith
  have hfac10 : 0 ≤ 2 * (goodEventBernsteinHeight t + besselArcsineCenteringAllowance) + 1 := by
    linarith
  have hmul := mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
  unfold paperOneJumpLogConst
  nlinarith

/-- Lower bound for the normalized half-window deviation. -/
theorem normalized_paperDeviation_lower {t : ℝ} (ht : 4 ≤ t) :
    Real.sqrt t * Real.log t / paperOneJumpLogConst ≤
      (Real.sqrt t * Real.log (t + 2) ^ 3) /
        (2 * (2 * (goodEventBernsteinHeight t + besselArcsineCenteringAllowance) + 1) *
          (1 + Real.log (paperLagCutoff t : ℝ))) := by
  let L := 2 * (2 * (goodEventBernsteinHeight t + besselArcsineCenteringAllowance) + 1) *
    (1 + Real.log (paperLagCutoff t : ℝ))
  let C := paperOneJumpLogConst
  let l := Real.log t
  have hl : 1 ≤ l := by
    have H := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (by linarith : 3 ≤ t))
    simpa only [Real.log_exp] using H
  have hl0 : 0 < l := by linarith
  have hC : 0 < C := paperOneJumpLogConst_pos
  have hR0 : 0 ≤ goodEventBernsteinHeight t + besselArcsineCenteringAllowance :=
    add_nonneg (goodEventBernsteinHeight_nonneg (by linarith))
      besselArcsineCenteringAllowance_pos.le
  have hJ1 := one_le_paperLagCutoff (by linarith : 1 ≤ t)
  have hlogJ0 : 0 ≤ Real.log (paperLagCutoff t : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hJ1)
  have hL : 0 < L := by dsimp [L]; positivity
  have hle : L ≤ C * l ^ 2 := paperOneJump_le_log_sq ht
  have ht0 : 0 < t := by linarith
  have hlog : l ≤ Real.log (t + 2) := Real.log_le_log ht0 (by linarith)
  have hcube : l ^ 3 ≤ Real.log (t + 2) ^ 3 :=
    pow_le_pow_left₀ (by linarith) hlog 3
  have hnum : Real.sqrt t * l ^ 3 ≤ Real.sqrt t * Real.log (t + 2) ^ 3 :=
    mul_le_mul_of_nonneg_left hcube (Real.sqrt_nonneg _)
  have hlog2 : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
  have hdiv := div_le_div₀ (show 0 ≤ Real.sqrt t * Real.log (t + 2) ^ 3 by positivity)
    hnum hL hle
  have hsimplify : Real.sqrt t * l ^ 3 / (C * l ^ 2) = Real.sqrt t * l / C := by
    field_simp
  rw [hsimplify] at hdiv
  exact hdiv

/-- The exact logarithmic-square Bernstein exponent bound at the paper scale. -/
theorem paper_bernstein_exponent_lower {t : ℝ} (ht : 48 ≤ t) :
    (1 / paperConcentrationLogConst) * (Real.log t) ^ 2 ≤
      ((Real.sqrt t * Real.log (t + 2) ^ 3) /
        (2 * (2 * (goodEventBernsteinHeight t + besselArcsineCenteringAllowance) + 1) *
          (1 + Real.log (paperLagCutoff t : ℝ)))) ^ 2 /
        (16 * ((Real.sqrt t * Real.log (t + 2) ^ 3) /
          (2 * (2 * (goodEventBernsteinHeight t + besselArcsineCenteringAllowance) + 1) *
            (1 + Real.log (paperLagCutoff t : ℝ))) +
          2 * totalCountMean (besselWindowPMF
            (clippedSiteWindow (goodEventRadius t) (paperLagCutoff t)) (2 * t)))) := by
  let C := paperOneJumpLogConst
  let K := paperConcentrationLogConst
  let l := Real.log t
  let L := 2 * (2 * (goodEventBernsteinHeight t + besselArcsineCenteringAllowance) + 1) *
    (1 + Real.log (paperLagCutoff t : ℝ))
  let μ := totalCountMean (besselWindowPMF
    (clippedSiteWindow (goodEventRadius t) (paperLagCutoff t)) (2 * t))
  let a := Real.sqrt t * Real.log (t + 2) ^ 3 / L
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hl : 1 ≤ l := by
    have H := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (by linarith : 3 ≤ t))
    simpa only [Real.log_exp] using H
  have hl0 : 0 < l := by linarith
  have hC : 0 < C := paperOneJumpLogConst_pos
  have hC4 : 4 ≤ C := four_le_paperOneJumpLogConst
  have hK : K = 1856 * C ^ 2 := rfl
  have hKpos : 0 < K := paperConcentrationLogConst_pos
  have hμ : 0 < μ := by
    apply totalCountMean_besselWindow_pos
    exact neg_one_mem_clippedSiteWindow (one_le_paperLagCutoff ht1)
  have hμle : μ ≤ 29 * t := totalCountMean_paperSiteWindow_le (by linarith) (2 * t)
  have ha0 : 0 ≤ a := by
    have hlog : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
    have hR0 : 0 ≤ goodEventBernsteinHeight t + besselArcsineCenteringAllowance :=
      add_nonneg (goodEventBernsteinHeight_nonneg (by linarith))
        besselArcsineCenteringAllowance_pos.le
    have hlogJ0 : 0 ≤ Real.log (paperLagCutoff t : ℝ) :=
      Real.log_nonneg (by exact_mod_cast one_le_paperLagCutoff ht1)
    dsimp [a, L]
    positivity
  have ha : Real.sqrt t * l / C ≤ a := normalized_paperDeviation_lower (by linarith)
  have hq0 : 0 ≤ Real.sqrt t * l / C := by positivity
  have hlogsqrt : l ≤ 2 * Real.sqrt t := by
    have h := Real.log_le_rpow_div (x := t) (ε := (1 / 2 : ℝ)) ht0.le (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    norm_num [div_eq_mul_inv] at h
    simpa only [l, mul_comm] using h
  have hlsq : l ^ 2 ≤ 2 * (Real.sqrt t * l) := by
    have h := mul_le_mul_of_nonneg_right hlogsqrt hl0.le
    nlinarith
  have hdenpos : 0 < 16 * (a + 2 * μ) := by positivity
  change (1 / K) * l ^ 2 ≤ a ^ 2 / (16 * (a + 2 * μ))
  by_cases hcase : 2 * μ ≤ a
  · have ha_pos : 0 < a := lt_of_lt_of_le (by positivity : 0 < 2 * μ) hcase
    have hden : 16 * (a + 2 * μ) ≤ 32 * a := by nlinarith
    have hratio : a / 32 ≤ a ^ 2 / (16 * (a + 2 * μ)) := by
      apply (le_div_iff₀ hdenpos).2
      have hmul := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ a / 32)
      nlinarith [sq_nonneg a]
    have hcoef : (1 / K) * l ^ 2 ≤ a / 32 := by
      have hfirst : l ^ 2 / (64 * C) ≤ a / 32 := by
        have hmul : l ^ 2 / (64 * C) ≤ (2 * (Real.sqrt t * l)) / (64 * C) :=
          (div_le_div_iff_of_pos_right (by positivity : 0 < 64 * C)).2 hlsq
        have hqa : Real.sqrt t * l / (32 * C) ≤ a / 32 := by
          have h := div_le_div_of_nonneg_right ha (by norm_num : (0 : ℝ) ≤ 32)
          have heq : Real.sqrt t * l / (32 * C) = Real.sqrt t * l / C / 32 := by ring
          rw [heq]
          exact h
        calc
          l ^ 2 / (64 * C) ≤ (2 * (Real.sqrt t * l)) / (64 * C) := hmul
          _ = Real.sqrt t * l / (32 * C) := by ring
          _ ≤ a / 32 := hqa
      have hKC : 64 * C ≤ K := by rw [hK]; nlinarith [sq_nonneg C]
      have hpos1 : 0 < 64 * C := by positivity
      have hdiv : l ^ 2 / K ≤ l ^ 2 / (64 * C) :=
        div_le_div_of_nonneg_left (sq_nonneg l) hpos1 hKC
      have hleft : (1 / K) * l ^ 2 ≤ l ^ 2 / (64 * C) := by
        convert hdiv using 1 <;> ring
      exact hleft.trans hfirst
    exact hcoef.trans hratio
  · have hcase' : a < 2 * μ := lt_of_not_ge hcase
    have hden : 16 * (a + 2 * μ) ≤ 64 * μ := by nlinarith
    have hratio : a ^ 2 / (64 * μ) ≤ a ^ 2 / (16 * (a + 2 * μ)) :=
      div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) hden
    have hcoef : (1 / K) * l ^ 2 ≤ a ^ 2 / (64 * μ) := by
      apply (le_div_iff₀ (by positivity : 0 < 64 * μ)).2
      have hsq : (Real.sqrt t * l / C) ^ 2 ≤ a ^ 2 :=
        pow_le_pow_left₀ hq0 ha 2
      have hsqrt : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0.le
      have hmul : ((1 / K) * l ^ 2) * (64 * μ) ≤ (Real.sqrt t * l / C) ^ 2 := by
        rw [hK]
        have hμnonneg : 0 ≤ μ := hμ.le
        have hnon : 0 ≤ 64 * l ^ 2 / (1856 * C ^ 2) := by positivity
        have hμ' := mul_le_mul_of_nonneg_left hμle hnon
        have heq : ((1 / (1856 * C ^ 2)) * l ^ 2) * (64 * μ) =
            (64 * l ^ 2 / (1856 * C ^ 2)) * μ := by ring
        rw [heq]
        apply hμ'.trans
        have hqeq : (Real.sqrt t * l / C) ^ 2 = t * l ^ 2 / C ^ 2 := by
          rw [div_pow, mul_pow, hsqrt]
        rw [hqeq]
        field_simp [hC.ne'] <;> norm_num
      exact hmul.trans hsq
    exact hcoef.trans hratio

/-- **Actual clipped concentration at the paper scale, with an explicit
positive logarithmic-square rate.** -/
theorem measureReal_clippedConcentrationBad_paperScale_le
    (t : ℝ≥0) (ht : 48 ≤ (t : ℝ)) :
    (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real
        (clippedConcentrationBad t (clippedReferenceFunctional (t : ℝ)
          (paperLagCutoff (t : ℝ))
          (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance))) ≤
      6 * Real.exp (-(1 / (4 * paperConcentrationLogConst)) *
        (Real.log ((t : ℝ) + 2)) ^ 2) := by
  let C := paperConcentrationLogConst
  let l := Real.log (t : ℝ)
  let l₂ := Real.log ((t : ℝ) + 2)
  have hbase := measureReal_clippedConcentrationBad_le_six_mul_exp t
    (one_le_paperLagCutoff (by linarith : 1 ≤ (t : ℝ)))
    (add_nonneg (goodEventBernsteinHeight_nonneg (by linarith : 3 ≤ (t : ℝ)))
      besselArcsineCenteringAllowance_pos.le)
  have hexp := paper_bernstein_exponent_lower ht
  have ht0 : 0 < (t : ℝ) := by linarith
  have hl : 1 ≤ l := by
    have H := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (by linarith : 3 ≤ (t : ℝ)))
    simpa only [Real.log_exp, l] using H
  have hlogtwo : l₂ ≤ 2 * l := by
    have hsq : (t : ℝ) + 2 ≤ (t : ℝ) ^ 2 := by nlinarith
    have h := Real.log_le_log (by positivity : 0 < (t : ℝ) + 2) hsq
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hlsq : l₂ ^ 2 ≤ 4 * l ^ 2 := by
    have hl₂0 : 0 ≤ l₂ := Real.log_nonneg (by linarith)
    have h := pow_le_pow_left₀ hl₂0 hlogtwo 2
    nlinarith
  have hC : 0 < C := paperConcentrationLogConst_pos
  let E : ℝ := ((Real.sqrt (t : ℝ) * l₂ ^ 3) /
    (2 * (2 * (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance) + 1) *
      (1 + Real.log (paperLagCutoff (t : ℝ) : ℝ)))) ^ 2 /
    (16 * ((Real.sqrt (t : ℝ) * l₂ ^ 3) /
      (2 * (2 * (goodEventBernsteinHeight (t : ℝ) + besselArcsineCenteringAllowance) + 1) *
        (1 + Real.log (paperLagCutoff (t : ℝ) : ℝ))) +
      2 * totalCountMean (besselWindowPMF
        (clippedSiteWindow (goodEventRadius (t : ℝ)) (paperLagCutoff (t : ℝ)))
          (2 * (t : ℝ)))))
  have hchain : (1 / (4 * C)) * l₂ ^ 2 ≤ E := by
    have hmul := mul_le_mul_of_nonneg_left hlsq (by positivity : 0 ≤ 1 / (4 * C))
    have heq : (1 / (4 * C)) * (4 * l ^ 2) = (1 / C) * l ^ 2 := by ring
    rw [heq] at hmul
    exact hmul.trans (by simpa only [E, C, l, l₂] using hexp)
  have hneg : -E ≤ -(1 / (4 * C)) * l₂ ^ 2 := by
    have h := neg_le_neg hchain
    simpa only [neg_mul] using h
  apply hbase.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 6)
  apply Real.exp_le_exp.mpr
  simpa only [E, C, l, l₂, neg_div] using hneg

end LargestTypicalDegrees.Concentration
