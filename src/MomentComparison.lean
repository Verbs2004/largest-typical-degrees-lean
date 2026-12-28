import ConditionalRounding

open scoped BigOperators Topology
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees.RandomizedRounding

/-- The two non-boundary terms in the standard reference-moment expansion. -/
noncomputable def roundedPsiMoment (L : BoundedLaw) : ℝ :=
  pairExpect L (fun z z' => referencePsi ((z - z' : ℤ) : ℝ))

/-- Their continuous cosine-difference analogue. -/
noncomputable def continuousPsiMoment (t : ℝ) : ℝ :=
  pairAngleAverage (fun a b => referencePsi (2 * t * (Real.cos a - Real.cos b)))

theorem roundedPsiMoment_eq (L : BoundedLaw) :
    roundedPsiMoment L = (1 / 2 : ℝ) * diffLogSecondMoment L -
      (3 / 4 : ℝ) * diffSecondMoment L := by
  unfold roundedPsiMoment referencePsi diffLogSecondMoment diffSecondMoment logSecond
  rw [pairExpect_sub, pairExpect_const_mul, pairExpect_const_mul]

theorem continuous_referencePsi : Continuous referencePsi := by
  exact (continuous_const.mul continuous_logSecond).sub (by fun_prop)

theorem continuousPsiMoment_eq (t : ℝ) :
    continuousPsiMoment t = (1 / 2 : ℝ) * continuousDiffLogSecondMoment t -
      (3 / 4 : ℝ) * continuousDiffSecondMoment t := by
  have hF : Continuous (Function.uncurry (fun a b =>
      (1 / 2 : ℝ) * logSecond (2 * t * (Real.cos a - Real.cos b)))) :=
    continuous_const.mul (continuous_logSecond.comp (by fun_prop))
  have hG : Continuous (Function.uncurry (fun a b =>
      (3 / 4 : ℝ) * (2 * t * (Real.cos a - Real.cos b)) ^ 2)) := by
    fun_prop
  unfold continuousPsiMoment referencePsi continuousDiffLogSecondMoment
    continuousDiffSecondMoment
  rw [pairAngleAverage_sub_of_continuous _ _ hF hG,
    pairAngleAverage_const_mul, pairAngleAverage_const_mul]

/-- Integrated comparison of the squared difference moments. -/
theorem abs_diffSecondMoment_arcsine_sub_le (t : ℝ) :
    |diffSecondMoment (arcsineRoundedLaw t) - continuousDiffSecondMoment t| ≤ 4 := by
  unfold diffSecondMoment continuousDiffSecondMoment
  rw [pairExpect_arcsineRoundedLaw]
  have hG : Continuous (Function.uncurry (fun a b =>
      (2 * t * (Real.cos a - Real.cos b)) ^ 2)) := by fun_prop
  rw [← pairAngleAverage_sub_of_continuous _ _ (continuous_roundedPairSum _ _) hG]
  apply abs_pairAngleAverage_le
  intro a b
  rw [roundedPairSum_eq_pairRoundSum]
  simpa only [mul_sub] using
    (abs_pairRoundSum_second_sub_le (abs_two_mul_cos_le t a) (abs_two_mul_cos_le t b))

/-- Integrated comparison of the absolute difference moments. -/
theorem abs_diffAbsMoment_arcsine_sub_le (t : ℝ) :
    |diffAbsMoment (arcsineRoundedLaw t) - continuousDiffAbsMoment t| ≤ 2 := by
  unfold diffAbsMoment continuousDiffAbsMoment
  rw [pairExpect_arcsineRoundedLaw]
  have hG : Continuous (Function.uncurry (fun a b =>
      |2 * t * (Real.cos a - Real.cos b)|)) := by fun_prop
  rw [← pairAngleAverage_sub_of_continuous _ _ (continuous_roundedPairSum _ _) hG]
  apply abs_pairAngleAverage_le
  intro a b
  rw [roundedPairSum_eq_pairRoundSum]
  simpa only [mul_sub] using
    (abs_pairRoundSum_abs_sub_le (abs_two_mul_cos_le t a) (abs_two_mul_cos_le t b))

/-- Integrated comparison for the logarithmic second-order moment. -/
theorem abs_arcsinePsi_sub_le (t : ℝ) :
    |roundedPsiMoment (arcsineRoundedLaw t) - continuousPsiMoment t| ≤
      200 + 2 * Real.log (2 * |2 * t| + 4) := by
  unfold roundedPsiMoment continuousPsiMoment
  rw [pairExpect_arcsineRoundedLaw]
  have hG : Continuous (Function.uncurry (fun a b =>
      referencePsi (2 * t * (Real.cos a - Real.cos b)))) :=
    continuous_referencePsi.comp (by fun_prop)
  rw [← pairAngleAverage_sub_of_continuous _ _ (continuous_roundedPairSum _ _) hG]
  apply abs_pairAngleAverage_le
  intro a b
  rw [roundedPairSum_eq_pairRoundSum]
  simpa only [mul_sub] using
    (abs_pairRoundSum_psi_sub_le (abs_two_mul_cos_le t a) (abs_two_mul_cos_le t b))

end LargestTypicalDegrees.RandomizedRounding
