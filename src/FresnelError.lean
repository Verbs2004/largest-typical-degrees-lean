/-
Explicit Abel-regularization error for the improper Fresnel integral.
-/
import FresnelAsymptotic

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

lemma norm_fresnelPartial_sub_improper_le_sixteen {a : ℝ} (ha : 0 < a) (R : ℝ) :
    ‖fresnelPartial a R - fresnelImproper a‖ ≤ 16 / Real.sqrt a := by
  have hs : Real.sqrt a ≤ Real.sqrt (2 * a) :=
    Real.sqrt_le_sqrt (by linarith)
  have hdiv : 16 / Real.sqrt (2 * a) ≤ 16 / Real.sqrt a :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 ha) hs
  calc
    ‖fresnelPartial a R - fresnelImproper a‖ ≤
        ‖fresnelPartial a R‖ + ‖fresnelImproper a‖ := norm_sub_le _ _
    _ ≤ 8 / Real.sqrt (2 * a) + 8 / Real.sqrt (2 * a) :=
      add_le_add (norm_fresnelPartial_le ha R) (norm_fresnelImproper_le ha)
    _ = 16 / Real.sqrt (2 * a) := by ring
    _ ≤ 16 / Real.sqrt a := hdiv

lemma integral_abelWeight_le {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    (∫ x in 0..r, 2 * ε * x * Real.exp (-ε * x ^ 2)) ≤ ε * r ^ 2 := by
  have hw : IntervalIntegrable (fun x : ℝ => 2 * ε * x * Real.exp (-ε * x ^ 2))
      volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  have hlin : IntervalIntegrable (fun x : ℝ => 2 * ε * x) volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  calc
    (∫ x in 0..r, 2 * ε * x * Real.exp (-ε * x ^ 2)) ≤
        ∫ x in 0..r, 2 * ε * x := by
      apply intervalIntegral.integral_mono_on hr hw hlin
      intro x hx
      have he : Real.exp (-ε * x ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have he0 : 0 ≤ ε * x ^ 2 := by positivity
        nlinarith
      have hx0 : 0 ≤ 2 * ε * x := mul_nonneg (by positivity) hx.1
      nlinarith
    _ = 2 * ε * ∫ x in 0..r, x := by rw [intervalIntegral.integral_const_mul]
    _ = ε * r ^ 2 := by rw [integral_id]; ring

lemma integral_exp_neg_mul_sq_le_gaussian {ε l R : ℝ}
    (hε : 0 < ε) (hl : 0 < l) (hlR : l ≤ R) :
    (∫ x in l..R, Real.exp (-ε * x ^ 2)) ≤ Real.sqrt (Real.pi / ε) / 2 := by
  rw [intervalIntegral.integral_of_le hlR]
  calc
    (∫ x in Set.Ioc l R, Real.exp (-ε * x ^ 2)) ≤
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-ε * x ^ 2) := by
      apply setIntegral_mono_set (integrable_exp_neg_mul_sq hε).integrableOn
        (ae_of_all _ (fun x => (Real.exp_pos _).le))
      filter_upwards [] with x
      intro hx
      exact hl.trans_le hx.1.le
    _ = Real.sqrt (Real.pi / ε) / 2 := integral_gaussian_Ioi ε

lemma norm_intervalIntegral_abel_error_le {a ε R : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hR : 1 / Real.sqrt a ≤ R) :
    ‖∫ x in 0..R, ((2 * ε * x * Real.exp (-ε * x ^ 2) : ℝ) : ℂ) *
      (fresnelPartial a x - fresnelImproper a)‖ ≤
        16 * ε / (a * Real.sqrt a) + (2 * ε / a) * Real.sqrt (Real.pi / ε) := by
  let r : ℝ := 1 / Real.sqrt a
  let w : ℝ → ℝ := fun x => 2 * ε * x * Real.exp (-ε * x ^ 2)
  let G : ℝ → ℂ := fun x => (w x : ℂ) * (fresnelPartial a x - fresnelImproper a)
  have hr : 0 < r := by dsimp [r]; positivity
  have hR' : r ≤ R := hR
  have hR0 : 0 ≤ R := hr.le.trans hR'
  have hGC : ∀ x, ‖fresnelPartial a x - fresnelImproper a‖ ≤ 16 / Real.sqrt a :=
    norm_fresnelPartial_sub_improper_le_sixteen ha
  have hGint : Integrable G :=
    integrable_abelWeight_mul hε _ (continuous_fresnelPartial a |>.sub continuous_const)
      hGC
  have hsplit : (∫ x in 0..r, G x) + (∫ x in r..R, G x) = ∫ x in 0..R, G x :=
    intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := r) (c := R)
      hGint.intervalIntegrable hGint.intervalIntegrable
  have hnorm := norm_add_le (∫ x in 0..r, G x) (∫ x in r..R, G x)
  change ‖∫ x in 0..R, G x‖ ≤ _
  rw [← hsplit]
  have hnearInt : (∫ x in 0..r, w x) ≤ ε * r ^ 2 := integral_abelWeight_le hε hr.le
  have hnear : ‖∫ x in 0..r, G x‖ ≤ 16 * ε / (a * Real.sqrt a) := by
    calc
      ‖∫ x in 0..r, G x‖ ≤ ∫ x in 0..r, ‖G x‖ :=
        intervalIntegral.norm_integral_le_integral_norm hr.le
      _ ≤ ∫ x in 0..r, (16 / Real.sqrt a) * w x := by
        apply intervalIntegral.integral_mono_on hr.le hGint.norm.intervalIntegrable
          (by apply ContinuousOn.intervalIntegrable; dsimp [w]; fun_prop)
        intro x hx
        have hw : 0 ≤ w x := by
          dsimp [w]
          exact mul_nonneg (mul_nonneg (by positivity) hx.1) (Real.exp_pos _).le
        rw [show ‖G x‖ = w x * ‖fresnelPartial a x - fresnelImproper a‖ by
          dsimp [G]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]]
        nlinarith [hGC x]
      _ = (16 / Real.sqrt a) * ∫ x in 0..r, w x := by
        rw [intervalIntegral.integral_const_mul]
      _ ≤ (16 / Real.sqrt a) * (ε * r ^ 2) := by
        exact mul_le_mul_of_nonneg_left hnearInt (by positivity)
      _ = 16 * ε / (a * Real.sqrt a) := by
        have hs : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
        dsimp [r]
        field_simp [ne_of_gt ha, ne_of_gt (Real.sqrt_pos.2 ha)]
        nlinarith
  have hfarGauss : (∫ x in r..R, Real.exp (-ε * x ^ 2)) ≤
      Real.sqrt (Real.pi / ε) / 2 := integral_exp_neg_mul_sq_le_gaussian hε hr hR'
  have hfar : ‖∫ x in r..R, G x‖ ≤ (2 * ε / a) * Real.sqrt (Real.pi / ε) := by
    calc
      ‖∫ x in r..R, G x‖ ≤ ∫ x in r..R, ‖G x‖ :=
        intervalIntegral.norm_integral_le_integral_norm hR'
      _ ≤ ∫ x in r..R, (2 / a) * (2 * ε * Real.exp (-ε * x ^ 2)) := by
        apply intervalIntegral.integral_mono_on hR' hGint.norm.intervalIntegrable
          (by apply ContinuousOn.intervalIntegrable; fun_prop)
        intro x hx
        have hxpos : 0 < x := hr.trans_le hx.1
        have hw : 0 ≤ w x := by
          dsimp [w]
          exact mul_nonneg (mul_nonneg (by positivity) hxpos.le) (Real.exp_pos _).le
        rw [show ‖G x‖ = w x * ‖fresnelPartial a x - fresnelImproper a‖ by
          dsimp [G]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]]
        calc
          w x * ‖fresnelPartial a x - fresnelImproper a‖ ≤
              w x * (2 / (a * x)) := by
            exact mul_le_mul_of_nonneg_left
              (norm_fresnelPartial_sub_improper_le ha hxpos) hw
          _ = (2 / a) * (2 * ε * Real.exp (-ε * x ^ 2)) := by
            dsimp [w]
            field_simp [ne_of_gt ha, ne_of_gt hxpos]
      _ = (2 / a) * (2 * ε) * ∫ x in r..R, Real.exp (-ε * x ^ 2) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring
      _ ≤ (2 / a) * (2 * ε) * (Real.sqrt (Real.pi / ε) / 2) := by
        exact mul_le_mul_of_nonneg_left hfarGauss (by positivity)
      _ = (2 * ε / a) * Real.sqrt (Real.pi / ε) := by ring
  exact hnorm.trans (add_le_add hnear hfar)

/-- Explicit error between the Abel Gaussian and the genuine improper
Fresnel integral. -/
theorem norm_gaussian_sub_fresnelImproper_le {a ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) :
    ‖(∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-((ε : ℂ) + (a : ℂ) * Complex.I) * (x : ℂ) ^ 2)) -
        fresnelImproper a‖ ≤
      16 * ε / (a * Real.sqrt a) + (2 * ε / a) * Real.sqrt (Real.pi / ε) := by
  rw [integral_gaussian_sub_improper_eq_abel ha hε]
  let G : ℝ → ℂ := fun x => ((2 * ε * x * Real.exp (-ε * x ^ 2) : ℝ) : ℂ) *
    (fresnelPartial a x - fresnelImproper a)
  have hGint : Integrable G :=
    integrable_abelWeight_mul hε _ (continuous_fresnelPartial a |>.sub continuous_const)
      (norm_fresnelPartial_sub_improper_le_sixteen ha)
  have hlim : Tendsto (fun R : ℝ => ∫ x in 0..R, G x) atTop
      (𝓝 (∫ x in Set.Ioi (0 : ℝ), G x)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hGint.integrableOn tendsto_id
  apply le_of_tendsto hlim.norm
  filter_upwards [eventually_ge_atTop (1 / Real.sqrt a)] with R hR
  exact norm_intervalIntegral_abel_error_le ha hε hR

end LargestTypicalDegrees
