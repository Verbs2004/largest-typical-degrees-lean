/-
Deterministic reference, clipped-bound, and good-event-error estimates at the
paper scale.  These are coarse closed estimates, not new asymptotic inputs.
-/
import ClippedConcentrationScale

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.RandomizedRounding
open LargestTypicalDegrees.Poissonized
open LargestTypicalDegrees.PlancherelMaya

/-- A uniform scalar reference-profile coefficient. -/
noncomputable def paperReferenceAbsConst : ℝ := 256

/-- Coefficient in the clipped global bound `B ≤ C*t*log(t)^3`. -/
noncomputable def paperClippedBoundConst : ℝ :=
  paperReferenceAbsConst + 2 + 100 * paperClipHeightConst ^ 2

/-- Coefficient in the deterministic good-event error bound
`delta ≤ C*sqrt(t)*log(t)^2`. -/
noncomputable def paperGoodEventErrorConst : ℝ :=
  192 * Real.sqrt 2 * paperClipHeightConst +
    2 * paperClipHeightConst * uniformFirstVariationBound +
    2 * paperClipHeightConst + 50 * paperClipHeightConst ^ 2

lemma paperReferenceAbsConst_nonneg : 0 ≤ paperReferenceAbsConst := by
  unfold paperReferenceAbsConst
  norm_num

lemma paperClippedBoundConst_nonneg : 0 ≤ paperClippedBoundConst := by
  unfold paperClippedBoundConst
  have h := paperReferenceAbsConst_nonneg
  positivity

lemma paperGoodEventErrorConst_nonneg : 0 ≤ paperGoodEventErrorConst := by
  unfold paperGoodEventErrorConst
  have hC := paperClipHeightConst_pos.le
  have hU := uniformFirstVariationBound_nonneg
  positivity

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

lemma log_two_mul_le_two_mul_log {t : ℝ} (ht : 3 ≤ t) :
    Real.log (2 * t) ≤ 2 * Real.log t := by
  have hl : 1 ≤ Real.log t := by
    have H := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans ht)
    simpa using H
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : t ≠ 0)]
  have h2 := log_two_le_one
  linarith

lemma eight_mul_div_pi_sq_le {t : ℝ} (ht : 0 < t) : 8 * t / Real.pi ^ 2 ≤ t := by
  apply (div_le_iff₀ (by positivity : 0 < Real.pi ^ 2)).2
  have hp := Real.pi_gt_three
  have hp2 : 8 ≤ Real.pi ^ 2 := by nlinarith [sq_nonneg (Real.pi - 3)]
  calc
    8 * t ≤ Real.pi ^ 2 * t := mul_le_mul_of_nonneg_right hp2 ht.le
    _ = t * Real.pi ^ 2 := by ring

lemma abs_profileEnergy_goodEvent_le {t : ℝ} (ht : 48 ≤ t) :
    |profileEnergy (cellBox (goodEventRadius t)) t (smoothedArcsine t)| ≤
      paperReferenceAbsConst * t * Real.log t := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hl : 1 ≤ Real.log t := by
    have H := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (by linarith : 3 ≤ t))
    simpa using H
  have hN := arcsineRoundedLaw_radius_le_goodEventRadius (by linarith : 3 ≤ t)
  have hp := profileEnergy_cellBox_eq_of_le hN t (smoothedArcsine t)
    (fun i hi => smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox ht0
      (N := (arcsineRoundedLaw t).radius) le_rfl hi)
  have H := abs_arcsine_referenceEnergy_sub_main_le ht1
  change |profileEnergy (cellBox (arcsineRoundedLaw t).radius) t (smoothedArcsine t) -
    8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)| ≤ 209 + 9 * Real.log (2 * t) at H
  rw [← hp] at H
  have hlog := log_two_mul_le_two_mul_log (by linarith : 3 ≤ t)
  have herr : 209 + 9 * Real.log (2 * t) ≤ 227 * Real.log t := by nlinarith
  have hmain0 : 0 ≤ 8 * t / Real.pi ^ 2 := by positivity
  have hmain : |8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)| ≤ 8 * t := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * t / Real.pi ^ 2)]
    have hfrac := eight_mul_div_pi_sq_le ht0
    have hlogpi := abs_log_two_pi_le_eight
    have hmul := mul_le_mul hfrac hlogpi (abs_nonneg _) (by positivity)
    nlinarith
  have htri : |profileEnergy (cellBox (goodEventRadius t)) t (smoothedArcsine t)| ≤
      |profileEnergy (cellBox (goodEventRadius t)) t (smoothedArcsine t) -
        8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)| +
        |8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)| := by
    have h := abs_add_le
      (profileEnergy (cellBox (goodEventRadius t)) t (smoothedArcsine t) -
        8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi))
      (8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi))
    simpa only [sub_add_cancel] using h
  have htotal := htri.trans (add_le_add (H.trans herr) hmain)
  unfold paperReferenceAbsConst
  nlinarith [mul_nonneg ht0.le (by positivity : 0 ≤ Real.log t)]

lemma abs_binaryReferenceDiagonal_goodEvent_le {t : ℝ} (ht : 48 ≤ t) :
    |Real.log 2 * binaryReferenceDiagonal (goodEventRadius t) (smoothedArcsine t)| ≤
      2 * t := by
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hN := arcsineRoundedLaw_radius_le_goodEventRadius (by linarith : 3 ≤ t)
  have H := abs_binaryReferenceDiagonal_arcsine_sub_main_le_one_of_radius ht0 hN
  have hmain0 : 0 ≤ 8 * t / Real.pi ^ 2 := by positivity
  have hmain : |8 * t / Real.pi ^ 2| ≤ t := by
    rw [abs_of_nonneg hmain0]
    exact eight_mul_div_pi_sq_le ht0
  have htri : |binaryReferenceDiagonal (goodEventRadius t) (smoothedArcsine t)| ≤
      |binaryReferenceDiagonal (goodEventRadius t) (smoothedArcsine t) - 8 * t / Real.pi ^ 2| +
        |8 * t / Real.pi ^ 2| := by
    have h := abs_add_le
      (binaryReferenceDiagonal (goodEventRadius t) (smoothedArcsine t) - 8 * t / Real.pi ^ 2)
      (8 * t / Real.pi ^ 2)
    simpa only [sub_add_cancel] using h
  have hD : |binaryReferenceDiagonal (goodEventRadius t) (smoothedArcsine t)| ≤ 2 * t := by
    have h := htri.trans (add_le_add H hmain)
    linarith
  rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  have hlog := log_two_le_one
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmul := mul_le_mul hlog hD (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  linarith

lemma log_sq_le_sixteen_sqrt {t : ℝ} (ht : 4 ≤ t) :
    (Real.log t) ^ 2 ≤ 16 * Real.sqrt t := by
  have ht0 : 0 < t := by linarith
  have h := Real.log_le_rpow_div (x := t) (ε := (1 / 4 : ℝ)) ht0.le (by norm_num)
  have hs : (t ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, Real.sqrt_eq_rpow]
    norm_num
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have h' : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
    norm_num [div_eq_mul_inv] at h
    simpa [mul_comm] using h
  have hp := pow_le_pow_left₀ hlog0 h' 2
  rw [mul_pow, hs] at hp
  norm_num at hp
  exact hp

/-- Global clipped-reference bound at the paper lag and height. -/
theorem clippedReferenceBound_paperScale_le {t : ℝ} (ht : 48 ≤ t) :
    clippedReferenceBound t (paperLagCutoff t)
      (goodEventBernsteinHeight t + besselArcsineCenteringAllowance) ≤
      paperClippedBoundConst * t * (Real.log t) ^ 3 := by
  let R := goodEventBernsteinHeight t + besselArcsineCenteringAllowance
  let J := paperLagCutoff t
  let N := goodEventRadius t
  let l := Real.log t
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hl : 1 ≤ l := by
    have H := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (by linarith : 3 ≤ t))
    simpa only [Real.log_exp, l] using H
  have hR := paperHeight_le_log (by linarith : 3 ≤ t)
  have hR0 : 0 ≤ R := add_nonneg (goodEventBernsteinHeight_nonneg (by linarith))
    besselArcsineCenteringAllowance_pos.le
  have hN : (N : ℝ) ≤ 12 * t := goodEventRadius_le_twelve_mul (by linarith)
  have hJ : (J : ℝ) ≤ t := paperLagCutoff_le_self (by linarith)
  have hJ1 := one_le_paperLagCutoff ht1
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hJ1)
  have hlogJ0 : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg (by exact_mod_cast hJ1)
  have hlogJ : Real.log (J : ℝ) ≤ l := Real.log_le_log hJpos hJ
  have hRef := abs_profileEnergy_goodEvent_le ht
  have hD := abs_binaryReferenceDiagonal_goodEvent_le ht
  have hbox : ((2 * N + J : ℕ) : ℝ) ≤ 25 * t := by
    push_cast
    linarith
  have hfac : 1 + Real.log (J : ℝ) ≤ 2 * l := by linarith
  have hRsq : R ^ 2 ≤ paperClipHeightConst ^ 2 * l ^ 2 := by
    have h := pow_le_pow_left₀ hR0 hR 2
    nlinarith [sq_nonneg paperClipHeightConst, sq_nonneg l]
  have hquad : 2 * R ^ 2 * ((2 * N + J : ℕ) : ℝ) * (1 + Real.log (J : ℝ)) ≤
      100 * paperClipHeightConst ^ 2 * t * l ^ 3 := by
    have hbox0 : (0 : ℝ) ≤ ((2 * N + J : ℕ) : ℝ) := by positivity
    have hfac0 : 0 ≤ 1 + Real.log (J : ℝ) := by positivity
    have hRsq0 : 0 ≤ R ^ 2 := sq_nonneg R
    have hmul1 := mul_le_mul hRsq hbox (by positivity) (by positivity)
    have hmul2 := mul_le_mul hmul1 hfac (by positivity) (by positivity)
    have hmul3 := mul_le_mul_of_nonneg_left hmul2 (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  have hRef' : |profileEnergy (cellBox N) t (smoothedArcsine t)| ≤
      paperReferenceAbsConst * t * l ^ 3 := by
    apply hRef.trans
    have hnon : 0 ≤ paperReferenceAbsConst * t := by
      have h := paperReferenceAbsConst_nonneg
      positivity
    have hpow : l ≤ l ^ 3 := by nlinarith [sq_nonneg l]
    exact mul_le_mul_of_nonneg_left hpow hnon
  have hD' : |Real.log 2 * binaryReferenceDiagonal N (smoothedArcsine t)| ≤
      2 * t * l ^ 3 := by
    apply hD.trans
    have hpow : 1 ≤ l ^ 3 := by nlinarith [sq_nonneg l]
    nlinarith
  unfold clippedReferenceBound paperClippedBoundConst
  change |profileEnergy (cellBox N) t (smoothedArcsine t)| +
    2 * R ^ 2 * ((2 * N + J : ℕ) : ℝ) * (1 + Real.log (J : ℝ)) +
      |Real.log 2 * binaryReferenceDiagonal N (smoothedArcsine t)| ≤ _
  nlinarith

/-- Deterministic good-event error at the paper lag and height. -/
theorem goodEventLogError_paperScale_le {t : ℝ} (ht : 48 ≤ t) :
    goodEventLogError t (paperLagCutoff t)
      (goodEventBernsteinHeight t + besselArcsineCenteringAllowance) ≤
      paperGoodEventErrorConst * Real.sqrt t * (Real.log t) ^ 2 := by
  let R := goodEventBernsteinHeight t + besselArcsineCenteringAllowance
  let J := paperLagCutoff t
  let N := goodEventRadius t
  let l := Real.log t
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hl : 1 ≤ l := by
    have H := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (by linarith : 3 ≤ t))
    simpa only [Real.log_exp, l] using H
  have hR := paperHeight_le_log (by linarith : 3 ≤ t)
  change R ≤ paperClipHeightConst * l at hR
  have hC : 0 < paperClipHeightConst := paperClipHeightConst_pos
  have hU : 0 ≤ uniformFirstVariationBound := uniformFirstVariationBound_nonneg
  have hR0 : 0 ≤ R := add_nonneg (goodEventBernsteinHeight_nonneg (by linarith))
    besselArcsineCenteringAllowance_pos.le
  have hN : (N : ℝ) ≤ 12 * t := goodEventRadius_le_twelve_mul (by linarith)
  have hJ1 := one_le_paperLagCutoff ht1
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hJ1)
  have hJsqrt : Real.sqrt t ≤ (J : ℝ) := Nat.le_ceil _
  have hlsq := log_sq_le_sixteen_sqrt (by linarith : 4 ≤ t)
  have hfirst : 2 * R * (6 * Real.sqrt 2 * l ^ 3) ≤
      192 * Real.sqrt 2 * paperClipHeightConst * Real.sqrt t * l ^ 2 := by
    have hRmul := mul_le_mul_of_nonneg_left hR
      (by positivity : 0 ≤ 2 * (6 * Real.sqrt 2 * l ^ 3))
    have hl4 : l ^ 4 ≤ 16 * Real.sqrt t * l ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hlsq (sq_nonneg l)
      nlinarith
    have hmain : 12 * Real.sqrt 2 * paperClipHeightConst * l ^ 4 ≤
        192 * Real.sqrt 2 * paperClipHeightConst * Real.sqrt t * l ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hl4
        (by positivity : 0 ≤ 12 * Real.sqrt 2 * paperClipHeightConst)
      nlinarith
    nlinarith [hRmul, hmain]
  have hsecond : 2 * R * uniformFirstVariationBound ≤
      2 * paperClipHeightConst * uniformFirstVariationBound * Real.sqrt t * l ^ 2 := by
    have hRmul := mul_le_mul_of_nonneg_right hR
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) uniformFirstVariationBound_nonneg)
    have hsmall : l ≤ Real.sqrt t * l ^ 2 := by
      have hs : 1 ≤ Real.sqrt t := by
        rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
        exact Real.sqrt_le_sqrt ht1
      nlinarith [sq_nonneg l]
    have hmul := mul_le_mul_of_nonneg_left hsmall
      (by positivity : 0 ≤ 2 * paperClipHeightConst * uniformFirstVariationBound)
    nlinarith [hRmul, hmul]
  have hthird : Real.log 2 * (2 * R) ≤
      2 * paperClipHeightConst * Real.sqrt t * l ^ 2 := by
    have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hRmul := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 2 * Real.log 2)
    have hlog := log_two_le_one
    have hsmall : l ≤ Real.sqrt t * l ^ 2 := by
      have hs : 1 ≤ Real.sqrt t := by
        rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
        exact Real.sqrt_le_sqrt ht1
      nlinarith [sq_nonneg l]
    have hmul := mul_le_mul_of_nonneg_left hsmall
      (by positivity : 0 ≤ 2 * paperClipHeightConst)
    have hlogmul : 2 * Real.log 2 * (paperClipHeightConst * l) ≤
        2 * (paperClipHeightConst * l) := by
      have h := mul_le_mul_of_nonneg_right hlog
        (by positivity : 0 ≤ 2 * (paperClipHeightConst * l))
      nlinarith
    nlinarith [hRmul, hlogmul, hmul]
  have hRsq : R ^ 2 ≤ paperClipHeightConst ^ 2 * l ^ 2 := by
    have h := pow_le_pow_left₀ hR0 hR 2
    nlinarith [sq_nonneg paperClipHeightConst, sq_nonneg l]
  have htail : goodEventTailBound N J R ≤
      50 * paperClipHeightConst ^ 2 * Real.sqrt t * l ^ 2 := by
    unfold goodEventTailBound
    have hbox : ((2 * N + 1 : ℕ) : ℝ) ≤ 25 * t := by push_cast; linarith
    have hbox0 : (0 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by positivity
    have hnum : 2 * ((2 * N + 1 : ℕ) : ℝ) * R ^ 2 ≤
        50 * t * (paperClipHeightConst ^ 2 * l ^ 2) := by
      have h := mul_le_mul hbox hRsq (sq_nonneg R) (by positivity)
      nlinarith
    apply (div_le_iff₀ hJpos).2
    have htJ : t ≤ Real.sqrt t * (J : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hJsqrt (Real.sqrt_nonneg t)
      have hs : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht0.le
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left htJ
      (by positivity : 0 ≤ 50 * paperClipHeightConst ^ 2 * l ^ 2)
    nlinarith [hnum, hmul]
  unfold goodEventLogError paperGoodEventErrorConst
  change 2 * R * (6 * Real.sqrt 2 * l ^ 3) + 2 * R * uniformFirstVariationBound +
    Real.log 2 * (2 * R) + goodEventTailBound N J R ≤ _
  nlinarith

end LargestTypicalDegrees.Concentration
