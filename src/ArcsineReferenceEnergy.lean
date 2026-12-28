import MomentComparison
import AngleAverage

/-!
# Scalar reference energy of the arcsine-rounded law

The exact standard-moment expansion is evaluated at the actual arcsine-rounded
law.  The continuous second moment cancels the deterministic area/logarithm
terms, leaving the paper's leading term and four explicit error terms.
-/

noncomputable section

open scoped BigOperators Topology Real
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees.RandomizedRounding

/-- The conditional rounding variance averaged over the arcsine angle. -/
noncomputable def arcsineRoundingVariance (t : ℝ) : ℝ :=
  angleAverage (fun a => Int.fract (2 * t * Real.cos a) *
    (1 - Int.fract (2 * t * Real.cos a)))

lemma measurable_arcsineRoundingVariance_integrand (t : ℝ) :
    Measurable (fun a => Int.fract (2 * t * Real.cos a) *
      (1 - Int.fract (2 * t * Real.cos a))) := by
  exact (measurable_fract.comp (by fun_prop)).mul
    (measurable_const.sub (measurable_fract.comp (by fun_prop)))

lemma arcsineRoundingVariance_integrand_nonneg (t a : ℝ) :
    0 ≤ Int.fract (2 * t * Real.cos a) * (1 - Int.fract (2 * t * Real.cos a)) := by
  exact mul_nonneg (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)

lemma arcsineRoundingVariance_integrand_le_quarter (t a : ℝ) :
    Int.fract (2 * t * Real.cos a) * (1 - Int.fract (2 * t * Real.cos a)) ≤ 1 / 4 := by
  exact rounding_variance_le_quarter _

lemma intervalIntegrable_arcsineRoundingVariance_integrand (t : ℝ) :
    IntervalIntegrable (fun a => Int.fract (2 * t * Real.cos a) *
      (1 - Int.fract (2 * t * Real.cos a))) volume 0 Real.pi := by
  apply intervalIntegrable_of_measurable_bound
    (measurable_arcsineRoundingVariance_integrand t) (C := 1)
  intro a
  rw [Real.norm_eq_abs, abs_of_nonneg (arcsineRoundingVariance_integrand_nonneg t a)]
  exact (arcsineRoundingVariance_integrand_le_quarter t a).trans (by norm_num)

lemma arcsineRoundingVariance_nonneg (t : ℝ) : 0 ≤ arcsineRoundingVariance t := by
  apply angleAverage_nonneg
  intro a ha
  exact arcsineRoundingVariance_integrand_nonneg t a

lemma arcsineRoundingVariance_le_quarter (t : ℝ) : arcsineRoundingVariance t ≤ 1 / 4 := by
  unfold arcsineRoundingVariance angleAverage
  have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le
    (intervalIntegrable_arcsineRoundingVariance_integrand t) intervalIntegrable_const
    (fun a ha => arcsineRoundingVariance_integrand_le_quarter t a)
  calc
    (1 / Real.pi) * ∫ a in 0..Real.pi,
        Int.fract (2 * t * Real.cos a) * (1 - Int.fract (2 * t * Real.cos a)) ≤
        (1 / Real.pi) * ∫ _a in 0..Real.pi, (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 1 / 4 := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      field_simp [Real.pi_ne_zero]

/-- Exact second moment of the rounded law, divided by two. -/
theorem expect_arcsineRoundedLaw_sq_div_two (t : ℝ) :
    expect (arcsineRoundedLaw t) (fun z => (z : ℝ) ^ 2 / 2) =
      t ^ 2 + (1 / 2 : ℝ) * arcsineRoundingVariance t := by
  have hf : (fun z : ℤ => (z : ℝ) ^ 2 / 2) =
      (fun z : ℤ => (1 / 2 : ℝ) * (z : ℝ) ^ 2) := by
    funext z
    ring
  rw [hf, expect_arcsineRoundedLaw]
  simp_rw [expect_const_mul_left, expect_roundLaw_sq]
  calc
    _ = (1 / 2 : ℝ) * angleAverage (fun a =>
        (2 * t * Real.cos a) ^ 2 + Int.fract (2 * t * Real.cos a) *
          (1 - Int.fract (2 * t * Real.cos a))) := by
      have h := angleAverage_const_mul (fun a =>
        (2 * t * Real.cos a) ^ 2 + Int.fract (2 * t * Real.cos a) *
          (1 - Int.fract (2 * t * Real.cos a))) (1 / 2 : ℝ)
      convert h using 1 <;> ring
    _ = (1 / 2 : ℝ) * (angleAverage (fun a => (2 * t * Real.cos a) ^ 2) +
        angleAverage (fun a => Int.fract (2 * t * Real.cos a) *
          (1 - Int.fract (2 * t * Real.cos a)))) := by
      unfold angleAverage
      rw [intervalIntegral.integral_add
        (by apply Continuous.intervalIntegrable; fun_prop)
        (intervalIntegrable_arcsineRoundingVariance_integrand t)]
      ring
    _ = _ := by
      have hsecond : angleAverage (fun a => (2 * t * Real.cos a) ^ 2) = 2 * t ^ 2 :=
        reference_cos_second_moment t
      unfold arcsineRoundingVariance
      rw [hsecond]
      ring

/-- Evaluation of the continuous logarithmic/second-moment combination. -/
theorem continuousPsiMoment_main_errorForm {t : ℝ} (ht : 0 < t) :
    continuousPsiMoment t = 2 * t ^ 2 * Real.log t - t ^ 2 := by
  rw [continuousPsiMoment_eq, continuousDiffLogSecondMoment_eq ht,
    continuousDiffSecondMoment_eq]
  ring

/-- The exact scalar arcsine reference-energy identity. -/
theorem profileEnergy_arcsineRoundedLaw_eq_main_add_errors {t : ℝ} (ht : 0 < t) :
    profileEnergy (lawBox (arcsineRoundedLaw t).radius) t
        (profile (arcsineRoundedLaw t)) =
      8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi) -
        Real.log t * arcsineRoundingVariance t +
        (roundedPsiMoment (arcsineRoundedLaw t) - continuousPsiMoment t) +
        Real.log (2 * Real.pi) / 2 *
          (diffAbsMoment (arcsineRoundedLaw t) - continuousDiffAbsMoment t) +
        referenceMomentError (arcsineRoundedLaw t) := by
  rw [profileEnergy_tail_eq_standard_moments (arcsineRoundedLaw t)
      (symmetric_arcsineRoundedLaw t) t,
    expect_arcsineRoundedLaw_sq_div_two, ← roundedPsiMoment_eq,
    continuousPsiMoment_main_errorForm ht, continuousDiffAbsMoment_eq ht.le]
  ring

/-- The explicit sum of the four error majorants. -/
noncomputable def arcsineReferenceErrorBound (t : ℝ) : ℝ :=
  |Real.log t| / 4 + (200 + 2 * Real.log (2 * |2 * t| + 4)) +
    Real.log (2 * Real.pi) +
    (5 + Real.log (2 * ((arcsineRoundedLaw t).radius : ℝ) + 2)) / 12

/-- Explicit absolute error for the scalar arcsine reference energy. -/
theorem abs_profileEnergy_arcsineRoundedLaw_sub_main_le {t : ℝ} (ht : 0 < t) :
    |profileEnergy (lawBox (arcsineRoundedLaw t).radius) t
        (profile (arcsineRoundedLaw t)) -
      8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)| ≤
        arcsineReferenceErrorBound t := by
  rw [profileEnergy_arcsineRoundedLaw_eq_main_add_errors ht]
  have hq0 := arcsineRoundingVariance_nonneg t
  have hq1 := arcsineRoundingVariance_le_quarter t
  have hlogq : |Real.log t * arcsineRoundingVariance t| ≤ |Real.log t| / 4 := by
    rw [abs_mul, abs_of_nonneg hq0]
    calc
      |Real.log t| * arcsineRoundingVariance t ≤ |Real.log t| * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hq1 (abs_nonneg _)
      _ = |Real.log t| / 4 := by ring
  have hpsi := abs_arcsinePsi_sub_le t
  have hdiff := abs_diffAbsMoment_arcsine_sub_le t
  have hlogpos : 0 ≤ Real.log (2 * Real.pi) / 2 := by
    have hp : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact div_nonneg (Real.log_pos hp).le (by norm_num)
  have hcoef : |Real.log (2 * Real.pi) / 2 *
      (diffAbsMoment (arcsineRoundedLaw t) - continuousDiffAbsMoment t)| ≤
        Real.log (2 * Real.pi) := by
    rw [abs_mul, abs_of_nonneg hlogpos]
    calc
      Real.log (2 * Real.pi) / 2 *
          |diffAbsMoment (arcsineRoundedLaw t) - continuousDiffAbsMoment t| ≤
        Real.log (2 * Real.pi) / 2 * 2 :=
      mul_le_mul_of_nonneg_left hdiff hlogpos
      _ = Real.log (2 * Real.pi) := by ring
  have href := abs_referenceMomentError_le (arcsineRoundedLaw t)
  calc
    _ = |(-Real.log t * arcsineRoundingVariance t +
        (roundedPsiMoment (arcsineRoundedLaw t) - continuousPsiMoment t)) +
        (Real.log (2 * Real.pi) / 2 *
          (diffAbsMoment (arcsineRoundedLaw t) - continuousDiffAbsMoment t) +
          referenceMomentError (arcsineRoundedLaw t))| := by
      congr 1
      ring
    _ ≤ |(-Real.log t * arcsineRoundingVariance t +
        (roundedPsiMoment (arcsineRoundedLaw t) - continuousPsiMoment t))| +
        |Real.log (2 * Real.pi) / 2 *
          (diffAbsMoment (arcsineRoundedLaw t) - continuousDiffAbsMoment t) +
          referenceMomentError (arcsineRoundedLaw t)| := abs_add_le _ _
    _ ≤ (|-Real.log t * arcsineRoundingVariance t| +
        |roundedPsiMoment (arcsineRoundedLaw t) - continuousPsiMoment t|) +
        (|Real.log (2 * Real.pi) / 2 *
          (diffAbsMoment (arcsineRoundedLaw t) - continuousDiffAbsMoment t)| +
          |referenceMomentError (arcsineRoundedLaw t)|) :=
      add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ = |Real.log t * arcsineRoundingVariance t| +
        |roundedPsiMoment (arcsineRoundedLaw t) - continuousPsiMoment t| +
        |Real.log (2 * Real.pi) / 2 *
          (diffAbsMoment (arcsineRoundedLaw t) - continuousDiffAbsMoment t)| +
          |referenceMomentError (arcsineRoundedLaw t)| := by
      rw [neg_mul, abs_neg]
      ring
    _ ≤ arcsineReferenceErrorBound t := by
      unfold arcsineReferenceErrorBound
      linarith

end LargestTypicalDegrees.RandomizedRounding
