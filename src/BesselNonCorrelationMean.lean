/-
The non-correlation part of the Poissonized Bessel mean.

The exact tent expansion has main term `8*t*log(2*pi)/pi^2` and
logarithmic error.  The remaining correlation series is displayed explicitly.
-/
import BesselMomentComparison
import ReferenceEnergyFinal
import DiscreteSineEntropy

open scoped BigOperators Topology Nat Real Complex ENNReal
open Filter MeasureTheory ProbabilityTheory Set Asymptotics

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The non-correlation part of the paper's mean formula. -/
noncomputable def besselNonCorrelationMean (t : ℝ) : ℝ :=
  t ^ 2 - 2 * Real.log t *
      (∫ z : ℤ × ℤ, (z.1 : ℝ) ^ 2 / 2 ∂besselPairMeasure t) +
    ∫ z : ℤ × ℤ,
      (tentReferenceMain (diffSize z.1 z.2) + tentError (diffSize z.1 z.2))
      ∂besselPairMeasure t

lemma integral_besselSquareSecondMoment (t : ℝ) :
    (∫ z : ℤ, (z : ℝ) ^ 2 ∂(besselSquarePMF t).toMeasure) = 2 * t ^ 2 := by
  have h2 := integrable_intCast_pow_besselSquarePMF 2 t
  rw [PMF.integral_eq_tsum _ _ h2]
  simpa only [smul_eq_mul, besselSquarePMF_apply_toReal, mul_comm] using
    tsum_secondMoment_besselSquarePMF t

lemma integral_besselPairFirst_sq (t : ℝ) :
    (∫ z : ℤ × ℤ, (z.1 : ℝ) ^ 2 / 2 ∂besselPairMeasure t) = t ^ 2 := by
  have h2 := integrable_intCast_pow_besselSquarePMF 2 t
  change (∫ z : ℤ × ℤ, (z.1 : ℝ) ^ 2 / 2
    ∂(besselSquarePMF t).toMeasure.prod (besselSquarePMF t).toMeasure) = _
  rw [integral_div, integral_prod _ (h2.comp_fst _)]
  simp [integral_besselSquareSecondMoment, measureReal_def]

lemma integral_besselPairFirst_sq_div_two (t : ℝ) :
    (∫ z : ℤ × ℤ, (z.1 : ℝ) ^ 2 / 2 ∂besselPairMeasure t) = t ^ 2 :=
  integral_besselPairFirst_sq t

lemma log_add_two_le_log_four_mul_add_sq_div_sq {t d : ℝ}
    (ht : 1 ≤ t) (hd : 0 ≤ d) : Real.log (d + 2) ≤ Real.log (4 * t) + d ^ 2 / t ^ 2 := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  by_cases hdt : d ≤ 2 * t
  · have hlog : Real.log (d + 2) ≤ Real.log (4 * t) := by
      apply Real.log_le_log (by positivity)
      nlinarith
    have hnonneg : 0 ≤ d ^ 2 / t ^ 2 := by positivity
    linarith
  · have hgt : 2 * t < d := lt_of_not_ge hdt
    have hd0 : 0 < d := by linarith
    have hd2 : 2 ≤ d := by linarith
    have hlog1 : Real.log (d + 2) ≤ Real.log (2 * d) := by
      apply Real.log_le_log (by positivity)
      nlinarith
    have hlog2 : Real.log (2 * d) = Real.log 2 + Real.log d :=
      Real.log_mul (by norm_num) hd0.ne'
    have hx2 : 2 < d / t := (lt_div_iff₀ ht0).2 hgt
    have hx : d / t - 1 ≤ d ^ 2 / t ^ 2 := by
      have hs : d / t ≤ (d / t) ^ 2 := by nlinarith [sq_nonneg (d / t)]
      calc
        d / t - 1 ≤ d / t := by linarith
        _ ≤ (d / t) ^ 2 := hs
        _ = d ^ 2 / t ^ 2 := by field_simp [ht0.ne'] <;> ring
    have hlog := Real.log_le_sub_one_of_pos (div_pos hd0 ht0)
    rw [Real.log_div hd0.ne' ht0.ne'] at hlog
    have hlog4 : Real.log (4 * t) = Real.log 4 + Real.log t :=
      Real.log_mul (by norm_num) ht0.ne'
    have h24 : Real.log 2 ≤ Real.log 4 := by
      apply Real.log_le_log (by norm_num)
      norm_num
    rw [hlog4]
    nlinarith

lemma integrable_tentError_besselPair {t : ℝ} (ht : 1 ≤ t) :
    Integrable (fun z : ℤ × ℤ => tentError (diffSize z.1 z.2)) (besselPairMeasure t) := by
  have hmajor : Integrable (fun z : ℤ × ℤ =>
      (5 + Real.log (4 * t) + ((besselPairDifference z : ℤ) : ℝ) ^ 2 / t ^ 2) / 12)
      (besselPairMeasure t) := by
    have h2 := integrable_besselPairDifference_pow 2 t
    have hconst : Integrable (fun _z : ℤ × ℤ => (5 + Real.log (4 * t)) / 12)
        (besselPairMeasure t) := integrable_const _
    have hquad : Integrable (fun z : ℤ × ℤ =>
        ((besselPairDifference z : ℤ) : ℝ) ^ 2 / (12 * t ^ 2)) (besselPairMeasure t) :=
      by
        simpa only [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          h2.const_mul ((t ^ 2 * 12)⁻¹)
    apply (hconst.add hquad).congr
    filter_upwards [] with z
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    change (5 + Real.log (4 * t)) / 12 + ((besselPairDifference z : ℤ) : ℝ) ^ 2 / (12 * t ^ 2) =
      (5 + Real.log (4 * t) + ((besselPairDifference z : ℤ) : ℝ) ^ 2 / t ^ 2) / 12
    field_simp [ht0.ne'] <;> ring
  apply Integrable.mono' hmajor Measurable.of_discrete.aestronglyMeasurable
  filter_upwards [] with z
  have hlog := log_add_two_le_log_four_mul_add_sq_div_sq ht
    (Nat.cast_nonneg (diffSize z.1 z.2))
  have hbound := abs_tentError_le (diffSize z.1 z.2)
  have hcast : ((diffSize z.1 z.2 : ℕ) : ℝ) = |((besselPairDifference z : ℤ) : ℝ)| := by
    simp [diffSize, besselPairDifference, Int.cast_abs]
  have hbound' : (5 + Real.log ((diffSize z.1 z.2 : ℝ) + 2)) / 12 ≤
      (5 + Real.log (4 * t) + ((besselPairDifference z : ℤ) : ℝ) ^ 2 / t ^ 2) / 12 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hlog' : Real.log ((diffSize z.1 z.2 : ℝ) + 2) ≤
        Real.log (4 * t) + ((besselPairDifference z : ℤ) : ℝ) ^ 2 / t ^ 2 := by
      rw [hcast] at hlog ⊢
      rw [sq_abs] at hlog
      exact hlog
    linarith [hlog']
  exact hbound.trans hbound'

lemma integral_tentReferenceMain_besselPair (t : ℝ) :
    (∫ z : ℤ × ℤ, tentReferenceMain (diffSize z.1 z.2) ∂besselPairMeasure t) =
      (1 / 2 : ℝ) * (∫ z : ℤ × ℤ, logSecond ((besselPairDifference z : ℤ) : ℝ)
        ∂besselPairMeasure t) -
      (3 / 4 : ℝ) * (∫ z : ℤ × ℤ, ((besselPairDifference z : ℤ) : ℝ) ^ 2
        ∂besselPairMeasure t) +
      Real.log (2 * Real.pi) / 2 *
        (∫ z : ℤ × ℤ, |((besselPairDifference z : ℤ) : ℝ)| ∂besselPairMeasure t) := by
  have hlog := integrable_logSecond_besselPairDifference t
  have h2 := integrable_besselPairDifference_pow 2 t
  have habs : Integrable (fun z : ℤ × ℤ => |((besselPairDifference z : ℤ) : ℝ)|)
      (besselPairMeasure t) := by
    simpa only [pow_one] using integrable_besselPairDifference_abs_pow 1 t
  have hfun : (fun z : ℤ × ℤ => tentReferenceMain (diffSize z.1 z.2)) =
      (fun z => (1 / 2 : ℝ) * logSecond ((besselPairDifference z : ℤ) : ℝ) -
        (3 / 4 : ℝ) * ((besselPairDifference z : ℤ) : ℝ) ^ 2 +
        Real.log (2 * Real.pi) / 2 * |((besselPairDifference z : ℤ) : ℝ)|) := by
    funext z
    have hcast : ((diffSize z.1 z.2 : ℕ) : ℝ) = |((besselPairDifference z : ℤ) : ℝ)| := by
      simp [diffSize, besselPairDifference, Int.cast_abs]
    unfold tentReferenceMain
    rw [hcast, sq_abs]
    unfold logSecond
    ring
  rw [hfun]
  calc
    _ = (∫ z : ℤ × ℤ, (1 / 2 : ℝ) * logSecond ((besselPairDifference z : ℤ) : ℝ) -
          (3 / 4 : ℝ) * ((besselPairDifference z : ℤ) : ℝ) ^ 2 ∂besselPairMeasure t) +
        ∫ z : ℤ × ℤ, Real.log (2 * Real.pi) / 2 *
          |((besselPairDifference z : ℤ) : ℝ)| ∂besselPairMeasure t :=
      integral_add ((hlog.const_mul (1 / 2 : ℝ)).sub (h2.const_mul (3 / 4 : ℝ)))
        (habs.const_mul (Real.log (2 * Real.pi) / 2))
    _ = _ := by
      rw [integral_sub (hlog.const_mul (1 / 2 : ℝ)) (h2.const_mul (3 / 4 : ℝ)),
        integral_const_mul, integral_const_mul, integral_const_mul]
      <;> ring


lemma integral_tentError_le_besselPair {t : ℝ} (ht : 1 ≤ t) :
    |(∫ z : ℤ × ℤ, tentError (diffSize z.1 z.2) ∂besselPairMeasure t)| ≤
      (9 + Real.log (4 * t)) / 12 := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hInt := integrable_tentError_besselPair ht
  have hmajor : Integrable (fun z : ℤ × ℤ =>
      (5 + Real.log (4 * t) + ((besselPairDifference z : ℤ) : ℝ) ^ 2 / t ^ 2) / 12)
      (besselPairMeasure t) := by
    have h2 := integrable_besselPairDifference_pow 2 t
    have hconst : Integrable (fun _z : ℤ × ℤ => (5 + Real.log (4 * t)) / 12)
        (besselPairMeasure t) := integrable_const _
    have hquad : Integrable (fun z : ℤ × ℤ =>
        ((besselPairDifference z : ℤ) : ℝ) ^ 2 / (12 * t ^ 2)) (besselPairMeasure t) :=
      by
        simpa only [one_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          h2.const_mul ((t ^ 2 * 12)⁻¹)
    apply (hconst.add hquad).congr
    filter_upwards [] with z
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    change (5 + Real.log (4 * t)) / 12 + ((besselPairDifference z : ℤ) : ℝ) ^ 2 / (12 * t ^ 2) =
      (5 + Real.log (4 * t) + ((besselPairDifference z : ℤ) : ℝ) ^ 2 / t ^ 2) / 12
    field_simp [ht0.ne'] <;> ring
  calc
    |(∫ z : ℤ × ℤ, tentError (diffSize z.1 z.2) ∂besselPairMeasure t)| ≤
        ∫ z : ℤ × ℤ, |tentError (diffSize z.1 z.2)| ∂besselPairMeasure t := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun z : ℤ × ℤ => tentError (diffSize z.1 z.2)))
    _ ≤ ∫ z : ℤ × ℤ,
        (5 + Real.log (4 * t) + ((besselPairDifference z : ℤ) : ℝ) ^ 2 / t ^ 2) / 12
        ∂besselPairMeasure t := by
      apply integral_mono_ae hInt.norm hmajor
      filter_upwards [] with z
      have hbound := abs_tentError_le (diffSize z.1 z.2)
      have hcast : ((diffSize z.1 z.2 : ℕ) : ℝ) = |((besselPairDifference z : ℤ) : ℝ)| := by
        simp [diffSize, besselPairDifference, Int.cast_abs]
      have hlog := log_add_two_le_log_four_mul_add_sq_div_sq ht
        (Nat.cast_nonneg (diffSize z.1 z.2))
      have hbound' : (5 + Real.log ((diffSize z.1 z.2 : ℝ) + 2)) / 12 ≤
          (5 + Real.log (4 * t) + ((besselPairDifference z : ℤ) : ℝ) ^ 2 / t ^ 2) / 12 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        have hlog' : Real.log ((diffSize z.1 z.2 : ℝ) + 2) ≤
            Real.log (4 * t) + ((besselPairDifference z : ℤ) : ℝ) ^ 2 / t ^ 2 := by
          rw [hcast] at hlog ⊢
          rw [sq_abs] at hlog
          exact hlog
        linarith [hlog']
      exact hbound.trans hbound'
    _ = (9 + Real.log (4 * t)) / 12 := by
      have h2 := integrable_besselPairDifference_pow 2 t
      have hfun : (fun z : ℤ × ℤ =>
          (5 + Real.log (4 * t) + ((besselPairDifference z : ℤ) : ℝ) ^ 2 / t ^ 2) / 12) =
          (fun z => (5 + Real.log (4 * t)) / 12 +
            (1 / (12 * t ^ 2)) * ((besselPairDifference z : ℤ) : ℝ) ^ 2) := by
        funext z
        field_simp <;> ring
      rw [hfun, integral_add (integrable_const _) (h2.const_mul _),
        integral_const, integral_const_mul, integral_besselPairDifference_sq]
      simp [measureReal_def]
      field_simp [ht0.ne'] <;> ring

lemma besselNonCorrelationMean_eq_moments {t : ℝ} (ht : 1 ≤ t) :
    besselNonCorrelationMean t =
      t ^ 2 - 2 * t ^ 2 * Real.log t +
        ((1 / 2 : ℝ) * (∫ z : ℤ × ℤ, logSecond ((besselPairDifference z : ℤ) : ℝ)
          ∂besselPairMeasure t) -
        (3 / 4 : ℝ) * (4 * t ^ 2) +
        Real.log (2 * Real.pi) / 2 *
          (∫ z : ℤ × ℤ, |((besselPairDifference z : ℤ) : ℝ)| ∂besselPairMeasure t)) +
        ∫ z : ℤ × ℤ, tentError (diffSize z.1 z.2) ∂besselPairMeasure t := by
  have hmain := integral_tentReferenceMain_besselPair t
  have herrInt := integrable_tentError_besselPair ht
  have hmainInt : Integrable (fun z : ℤ × ℤ => tentReferenceMain (diffSize z.1 z.2))
      (besselPairMeasure t) := by
    have hlog := integrable_logSecond_besselPairDifference t
    have h2 := integrable_besselPairDifference_pow 2 t
    have habs := integrable_besselPairDifference_abs_pow 1 t
    have hfun := integral_tentReferenceMain_besselPair t
    have hfunDef : (fun z : ℤ × ℤ => tentReferenceMain (diffSize z.1 z.2)) =
        (fun z => (1 / 2 : ℝ) * logSecond ((besselPairDifference z : ℤ) : ℝ) -
          (3 / 4 : ℝ) * ((besselPairDifference z : ℤ) : ℝ) ^ 2 +
          Real.log (2 * Real.pi) / 2 * |((besselPairDifference z : ℤ) : ℝ)|) := by
      funext z
      have hcast : ((diffSize z.1 z.2 : ℕ) : ℝ) = |((besselPairDifference z : ℤ) : ℝ)| := by
        simp [diffSize, besselPairDifference, Int.cast_abs]
      unfold tentReferenceMain
      rw [hcast, sq_abs]
      unfold logSecond
      ring
    rw [hfunDef]
    exact ((hlog.const_mul (1 / 2 : ℝ)).sub (h2.const_mul (3 / 4 : ℝ))).add
      (by simpa only [pow_one] using habs.const_mul (Real.log (2 * Real.pi) / 2))
  unfold besselNonCorrelationMean
  rw [integral_besselPairFirst_sq, integral_add hmainInt herrInt, hmain,
    integral_besselPairDifference_sq]
  ring

lemma besselNonCorrelationMean_sub_reference_main {t : ℝ} (ht : 1 ≤ t) :
    besselNonCorrelationMean t - 8 * t * Real.log (2 * Real.pi) / Real.pi ^ 2 =
      (1 / 2 : ℝ) * ((∫ z : ℤ × ℤ, logSecond ((besselPairDifference z : ℤ) : ℝ)
        ∂besselPairMeasure t) - continuousDiffLogSecondMoment t) +
      Real.log (2 * Real.pi) / 2 *
        ((∫ z : ℤ × ℤ, |((besselPairDifference z : ℤ) : ℝ)| ∂besselPairMeasure t) -
          continuousDiffAbsMoment t) +
      ∫ z : ℤ × ℤ, tentError (diffSize z.1 z.2) ∂besselPairMeasure t := by
  rw [besselNonCorrelationMean_eq_moments ht]
  have ht0 : 0 < t := by positivity
  have hlog := continuousDiffLogSecondMoment_eq ht0
  have habs := continuousDiffAbsMoment_eq ht0.le
  rw [hlog, habs]
  field_simp [Real.pi_ne_zero]
  ring

/-- The non-correlation mean has logarithmic error. -/
theorem abs_besselNonCorrelationMean_sub_reference_main_le {t : ℝ} (ht : 1 ≤ t) :
    |besselNonCorrelationMean t - 8 * t * Real.log (2 * Real.pi) / Real.pi ^ 2| ≤
      1288 + 257 * Real.log t := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have hdecomp := besselNonCorrelationMean_sub_reference_main ht
  have hA := abs_integral_logSecond_besselPairDifference_sub_continuousDiffLogSecondMoment_le ht
  have hB := abs_integral_besselPairDifference_sub_continuousDiffAbsMoment_le ht
  have hC := integral_tentError_le_besselPair ht
  rw [hdecomp]
  have hA' : |(1 / 2 : ℝ) * ((∫ z : ℤ × ℤ,
      logSecond ((besselPairDifference z : ℤ) : ℝ) ∂besselPairMeasure t) -
      continuousDiffLogSecondMoment t)| ≤ 257 + 256 * Real.log t := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith
  have hBpi : |Real.log (2 * Real.pi) / 2 *
      ((∫ z : ℤ × ℤ, |((besselPairDifference z : ℤ) : ℝ)| ∂besselPairMeasure t) -
        continuousDiffAbsMoment t)| ≤ 1030 := by
    have hlogpi := abs_log_two_pi_le_eight
    have hmul : |Real.log (2 * Real.pi) / 2 *
        ((∫ z : ℤ × ℤ, |((besselPairDifference z : ℤ) : ℝ)| ∂besselPairMeasure t) -
          continuousDiffAbsMoment t)| ≤ 4 * (2 / Real.pi * 386) := by
      rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        |Real.log (2 * Real.pi)| / 2 *
            |(∫ z : ℤ × ℤ, |((besselPairDifference z : ℤ) : ℝ)| ∂besselPairMeasure t) -
              continuousDiffAbsMoment t| ≤
            4 * (2 / Real.pi * 386) := by
          apply mul_le_mul (by linarith [hlogpi]) hB (abs_nonneg _) (by positivity)
        _ = 4 * (2 / Real.pi * 386) := rfl
    apply hmul.trans
    have hpi : 3088 / Real.pi ≤ 1030 := by
      apply (div_le_iff₀ Real.pi_pos).2
      nlinarith [Real.pi_gt_three]
    have heq : 4 * (2 / Real.pi * 386) = 3088 / Real.pi := by
      field_simp [Real.pi_ne_zero] <;> ring
    rw [heq]
    exact hpi
  have hC' : |(∫ z : ℤ × ℤ, tentError (diffSize z.1 z.2) ∂besselPairMeasure t)| ≤
      1 + Real.log t := by
    apply hC.trans
    have h4 : Real.log (4 * t) = Real.log 4 + Real.log t :=
      Real.log_mul (by norm_num) ht0.ne'
    rw [h4]
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at h ⊢
      exact h
    have hlog4 : Real.log 4 ≤ 2 := by
      have hdef : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [hdef]
      linarith
    nlinarith
  calc
    |(1 / 2 : ℝ) * ((∫ z : ℤ × ℤ, logSecond ((besselPairDifference z : ℤ) : ℝ)
        ∂besselPairMeasure t) - continuousDiffLogSecondMoment t) +
      Real.log (2 * Real.pi) / 2 *
        ((∫ z : ℤ × ℤ, |((besselPairDifference z : ℤ) : ℝ)| ∂besselPairMeasure t) -
          continuousDiffAbsMoment t) +
      ∫ z : ℤ × ℤ, tentError (diffSize z.1 z.2) ∂besselPairMeasure t| ≤
        |(1 / 2 : ℝ) * ((∫ z : ℤ × ℤ, logSecond ((besselPairDifference z : ℤ) : ℝ)
          ∂besselPairMeasure t) - continuousDiffLogSecondMoment t)| +
        |Real.log (2 * Real.pi) / 2 *
          ((∫ z : ℤ × ℤ, |((besselPairDifference z : ℤ) : ℝ)| ∂besselPairMeasure t) -
            continuousDiffAbsMoment t)| +
        |(∫ z : ℤ × ℤ, tentError (diffSize z.1 z.2) ∂besselPairMeasure t)| :=
      abs_add_three _ _ _
    _ ≤ (257 + 256 * Real.log t) + 1030 + (1 + Real.log t) :=
      add_le_add (add_le_add hA' hBpi) hC'
    _ = 1288 + 257 * Real.log t := by ring

/-- Exact `$H$-series` remainder of the non-correlation mean. -/
theorem besselNonCorrelationMean_sub_sineEntropyConstant (t : ℝ) :
    besselNonCorrelationMean t - sineEntropyConstant * t =
      (besselNonCorrelationMean t - 8 * t * Real.log (2 * Real.pi) / Real.pi ^ 2) -
        8 * t / Real.pi ^ 2 * ∑' k, entropyLogTerm k := by
  unfold sineEntropyConstant
  ring

end LargestTypicalDegrees
