/-
Comparison of the absolute and logarithmic second moments of the independent
Bessel difference `D` and its continuous cosine-difference reference `D₀`.
-/
import BesselCharacteristicError

open scoped BigOperators Topology Nat Real Complex ENNReal
open Filter MeasureTheory ProbabilityTheory Set Asymptotics

namespace LargestTypicalDegrees

open RandomizedRounding

lemma besselAbsCharacteristicMoment_sub_reference (t u : ℝ) :
    besselAbsCharacteristicMoment t u - referenceAbsCharacteristicMoment t u =
      -characteristicSquareDifference t u / u ^ 2 := by
  rw [besselAbsCharacteristicMoment_eq, referenceAbsCharacteristicMoment_eq]
  unfold characteristicSquareDifference
  ring

lemma besselLogCharacteristicMoment_sub_reference (t u : ℝ) :
    besselLogCharacteristicMoment t u - referenceLogCharacteristicMoment t u =
      characteristicSquareDifference t u / u ^ 3 := by
  rw [besselLogCharacteristicMoment_eq, referenceLogCharacteristicMoment_eq]
  unfold characteristicSquareDifference
  ring

lemma norm_besselAbsCharacteristicMoment_sub_reference (t u : ℝ) :
    ‖besselAbsCharacteristicMoment t u - referenceAbsCharacteristicMoment t u‖ =
      characteristicAbsError t u := by
  rw [besselAbsCharacteristicMoment_sub_reference]
  unfold characteristicAbsError
  simp only [norm_div, norm_neg, norm_pow, Real.norm_eq_abs, sq_abs]

lemma norm_besselLogCharacteristicMoment_sub_reference (t u : ℝ) (hu : 0 < u) :
    ‖besselLogCharacteristicMoment t u - referenceLogCharacteristicMoment t u‖ =
      characteristicLogError t u := by
  rw [besselLogCharacteristicMoment_sub_reference]
  unfold characteristicLogError
  simp only [norm_div, norm_pow, Real.norm_eq_abs, abs_of_pos hu]

lemma integrableOn_besselAbsCharacteristicMoment (t : ℝ) :
    IntegrableOn (besselAbsCharacteristicMoment t) (Set.Ioi 0) := by
  change Integrable (fun u : ℝ => ∫ z : ℤ × ℤ, cosKernel ((besselPairDifference z : ℤ) : ℝ) u ∂besselPairMeasure t) (volume.restrict (Set.Ioi 0))
  have h := (integrable_besselPair_cosKernel t).integral_prod_right
  exact h

lemma integrableOn_referenceAbsCharacteristicMoment (t : ℝ) :
    IntegrableOn (referenceAbsCharacteristicMoment t) (Set.Ioi 0) := by
  change Integrable (fun u : ℝ => ∫ z, cosKernel (referenceCircleDifference t z) u ∂referenceCirclePairMeasure) (volume.restrict (Set.Ioi 0))
  have h := (integrable_referenceCircleDifference_cosKernel t).integral_prod_right
  exact h

lemma integrableOn_besselLogCharacteristicMoment (t : ℝ) :
    IntegrableOn (besselLogCharacteristicMoment t) (Set.Ioi 0) := by
  change Integrable (fun u : ℝ => ∫ z : ℤ × ℤ, logCosineKernel ((besselPairDifference z : ℤ) : ℝ) u ∂besselPairMeasure t) (volume.restrict (Set.Ioi 0))
  have h := (integrable_besselPair_logCosineKernel t).integral_prod_right
  exact h

lemma integrableOn_referenceLogCharacteristicMoment (t : ℝ) :
    IntegrableOn (referenceLogCharacteristicMoment t) (Set.Ioi 0) := by
  change Integrable (fun u : ℝ => ∫ z, logCosineKernel (referenceCircleDifference t z) u ∂referenceCirclePairMeasure) (volume.restrict (Set.Ioi 0))
  have h := (integrable_referenceCircleDifference_logCosineKernel t).integral_prod_right
  exact h

/-- The absolute first moments differ by an absolute constant. -/
theorem abs_integral_besselPairDifference_sub_continuousDiffAbsMoment_le {t : ℝ}
    (ht : 1 ≤ t) :
    |(∫ z : ℤ × ℤ, |((besselPairDifference z : ℤ) : ℝ)| ∂besselPairMeasure t) -
      continuousDiffAbsMoment t| ≤ (2 / Real.pi) * 386 := by
  have hB := integrableOn_besselAbsCharacteristicMoment t
  have hR := integrableOn_referenceAbsCharacteristicMoment t
  have hdiff : (∫ z : ℤ × ℤ, |((besselPairDifference z : ℤ) : ℝ)|
      ∂besselPairMeasure t) - continuousDiffAbsMoment t =
      (2 / Real.pi) * ∫ u in Set.Ioi 0,
        (besselAbsCharacteristicMoment t u - referenceAbsCharacteristicMoment t u) := by
    rw [integral_abs_besselPairDifference_eq_fourier, continuousDiffAbsMoment_eq_fourier,
      integral_sub hB hR]
    ring
  have hnorm : |(∫ u in Set.Ioi 0,
      (besselAbsCharacteristicMoment t u - referenceAbsCharacteristicMoment t u))| ≤
      ∫ u in Set.Ioi 0, characteristicAbsError t u := by
    calc
      _ ≤ ∫ u in Set.Ioi 0,
          ‖besselAbsCharacteristicMoment t u - referenceAbsCharacteristicMoment t u‖ :=
        by simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (fun u : ℝ =>
            besselAbsCharacteristicMoment t u - referenceAbsCharacteristicMoment t u))
      _ ≤ _ := by
        apply integral_mono_ae (hB.sub hR).norm (integrableOn_characteristicAbsError ht)
        filter_upwards [] with u
        exact le_of_eq (norm_besselAbsCharacteristicMoment_sub_reference t u)
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
  calc
    (2 / Real.pi) * |(∫ u in Set.Ioi 0,
        (besselAbsCharacteristicMoment t u - referenceAbsCharacteristicMoment t u))| ≤
        (2 / Real.pi) * (∫ u in Set.Ioi 0, characteristicAbsError t u) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ (2 / Real.pi) * 386 :=
      mul_le_mul_of_nonneg_left (integral_characteristicAbsError_le ht) (by positivity)

/-- The logarithmic second moments differ by at most `2*(257+256*log t)`. -/
theorem abs_integral_logSecond_besselPairDifference_sub_continuousDiffLogSecondMoment_le
    {t : ℝ} (ht : 1 ≤ t) :
    |(∫ z : ℤ × ℤ, logSecond ((besselPairDifference z : ℤ) : ℝ)
      ∂besselPairMeasure t) - continuousDiffLogSecondMoment t| ≤
      2 * (257 + 256 * Real.log t) := by
  have hB := integrableOn_besselLogCharacteristicMoment t
  have hR := integrableOn_referenceLogCharacteristicMoment t
  have hdiff : (∫ z : ℤ × ℤ, logSecond ((besselPairDifference z : ℤ) : ℝ)
      ∂besselPairMeasure t) - continuousDiffLogSecondMoment t =
      2 * ∫ u in Set.Ioi 0,
        (besselLogCharacteristicMoment t u - referenceLogCharacteristicMoment t u) := by
    rw [integral_logSecond_besselPairDifference_eq_fourier,
      continuousDiffLogSecondMoment_eq_fourier, integral_sub hB hR]
    ring
  have hnorm : |(∫ u in Set.Ioi 0,
      (besselLogCharacteristicMoment t u - referenceLogCharacteristicMoment t u))| ≤
      ∫ u in Set.Ioi 0, characteristicLogError t u := by
    calc
      _ ≤ ∫ u in Set.Ioi 0,
          ‖besselLogCharacteristicMoment t u - referenceLogCharacteristicMoment t u‖ :=
        by simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (fun u : ℝ =>
            besselLogCharacteristicMoment t u - referenceLogCharacteristicMoment t u))
      _ ≤ _ := by
        apply integral_mono_ae (hB.sub hR).norm (integrableOn_characteristicLogError ht)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact le_of_eq (norm_besselLogCharacteristicMoment_sub_reference t u hu)
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    2 * |(∫ u in Set.Ioi 0,
        (besselLogCharacteristicMoment t u - referenceLogCharacteristicMoment t u))| ≤
        2 * (∫ u in Set.Ioi 0, characteristicLogError t u) :=
      mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ ≤ 2 * (257 + 256 * Real.log t) :=
      mul_le_mul_of_nonneg_left (integral_characteristicLogError_le ht) (by norm_num)

/-- `IsBigO` form of the absolute-moment comparison. -/
theorem isBigO_besselPairDifference_abs_sub_reference :
    (fun t : ℝ => (∫ z : ℤ × ℤ, |((besselPairDifference z : ℤ) : ℝ)|
      ∂besselPairMeasure t) - continuousDiffAbsMoment t) =O[atTop]
      (fun _ : ℝ => (1 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (2 / Real.pi * 386)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  simpa only [Real.norm_eq_abs, norm_one, mul_one] using
    abs_integral_besselPairDifference_sub_continuousDiffAbsMoment_le ht

/-- `IsBigO` form of the logarithmic second-moment comparison. -/
theorem isBigO_besselPairDifference_logSecond_sub_reference :
    (fun t : ℝ => (∫ z : ℤ × ℤ, logSecond ((besselPairDifference z : ℤ) : ℝ)
      ∂besselPairMeasure t) - continuousDiffLogSecondMoment t) =O[atTop]
      Real.log := by
  apply Asymptotics.IsBigO.of_bound 1026
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with t ht
  have ht0 : 0 < t := (Real.exp_pos 1).trans_le ht
  have hlog : 1 ≤ Real.log t := by
    have h := Real.log_le_log (Real.exp_pos 1) ht
    rw [Real.log_exp] at h
    exact h
  have ht1 : 1 ≤ t := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans ht
  have hmain := abs_integral_logSecond_besselPairDifference_sub_continuousDiffLogSecondMoment_le ht1
  simp only [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log t)]
  calc
    |(∫ z : ℤ × ℤ, logSecond ((besselPairDifference z : ℤ) : ℝ)
      ∂besselPairMeasure t) - continuousDiffLogSecondMoment t| ≤
        2 * (257 + 256 * Real.log t) := hmain
    _ ≤ 1026 * Real.log t := by nlinarith

end LargestTypicalDegrees
