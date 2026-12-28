/- Exact trigonometric integrals used by the reference-energy computation. -/
import Mathlib

open scoped BigOperators Topology
open Filter Interval Real intervalIntegral

namespace LargestTypicalDegrees

@[simp] theorem integral_cos_zero_pi : ∫ x in 0..Real.pi, Real.cos x = 0 := by
  rw [integral_cos]
  simp

theorem integral_sin_zero_pi : ∫ x in 0..Real.pi, Real.sin x = 2 := by
  rw [integral_sin]
  norm_num

theorem integral_sin_abs_zero_pi : ∫ x in 0..Real.pi, |Real.sin x| = 2 := by
  calc
    _ = ∫ x in 0..Real.pi, Real.sin x := by
      apply integral_congr
      intro x hx
      change |Real.sin x| = Real.sin x
      rw [abs_of_nonneg]
      exact Real.sin_nonneg_of_mem_Icc (by simpa [Set.uIcc_of_le Real.pi_pos.le] using hx)
    _ = 2 := integral_sin_zero_pi

@[simp] theorem integral_cos_sq_zero_pi : ∫ x in 0..Real.pi, Real.cos x ^ 2 = Real.pi / 2 := by
  rw [integral_cos_sq]
  simp

@[simp] theorem integral_sin_sq_zero_pi : ∫ x in 0..Real.pi, Real.sin x ^ 2 = Real.pi / 2 := by
  rw [integral_sin_sq]
  simp

/-- The second moment of `2t (cos A - cos B)` for two independent angles
uniform on `[0,π]`, written directly as an iterated interval integral. -/
theorem reference_second_moment (t : ℝ) :
    (1 / Real.pi ^ 2) * ∫ a in 0..Real.pi, ∫ b in 0..Real.pi,
      (2 * t * (Real.cos a - Real.cos b)) ^ 2 = 4 * t ^ 2 := by
  have hinner (a : ℝ) : (∫ b in 0..Real.pi, (2 * t * (Real.cos a - Real.cos b)) ^ 2) =
      4 * t ^ 2 * (Real.pi * Real.cos a ^ 2 + Real.pi / 2) := by
    calc
      _ = ∫ b in 0..Real.pi, (4 * t ^ 2) * (Real.cos a - Real.cos b) ^ 2 := by
        apply integral_congr
        intro b hb
        ring
      _ = 4 * t ^ 2 * ∫ b in 0..Real.pi, (Real.cos a - Real.cos b) ^ 2 := by
        rw [integral_const_mul]
      _ = 4 * t ^ 2 * ((Real.pi * Real.cos a ^ 2 - 0) + Real.pi / 2) := by
        congr 1
        simp_rw [sub_sq]
        rw [integral_add, integral_sub, integral_const_mul, integral_cos_zero_pi,
          integral_cos_sq_zero_pi]
        · simp
        · apply Continuous.intervalIntegrable
          fun_prop
        · apply Continuous.intervalIntegrable
          fun_prop
        · apply Continuous.intervalIntegrable
          fun_prop
        · apply Continuous.intervalIntegrable
          fun_prop
      _ = _ := by ring
  rw [integral_congr (fun a ha => hinner a), integral_const_mul, integral_add,
    integral_const_mul, integral_cos_sq_zero_pi]
  · simp only [integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
    ring
  · apply Continuous.intervalIntegrable
    fun_prop
  · apply Continuous.intervalIntegrable
    fun_prop

/-- The product-form absolute first moment.  This is the integral obtained
after the torus change of variables in the reference-energy lemma. -/
theorem reference_abs_sin_product (t : ℝ) (ht : 0 ≤ t) :
    (1 / Real.pi ^ 2) * ∫ a in 0..Real.pi, ∫ b in 0..Real.pi,
      |4 * t * Real.sin a * Real.sin b| = 16 * t / Real.pi ^ 2 := by
  have hinner (a : ℝ) (ha : a ∈ Set.uIcc (0 : ℝ) Real.pi) :
      (∫ b in 0..Real.pi, |4 * t * Real.sin a * Real.sin b|) =
        8 * t * Real.sin a := by
    have ha_sin : 0 ≤ Real.sin a := by
      apply Real.sin_nonneg_of_mem_Icc
      simpa [Set.uIcc_of_le Real.pi_pos.le] using ha
    calc
      _ = ∫ b in 0..Real.pi, |4 * t * Real.sin a| * |Real.sin b| := by
        apply integral_congr
        intro b hb
        change |4 * t * Real.sin a * Real.sin b| =
          |4 * t * Real.sin a| * |Real.sin b|
        exact abs_mul _ _
      _ = |4 * t * Real.sin a| * ∫ b in 0..Real.pi, |Real.sin b| := by
        rw [integral_const_mul]
      _ = 8 * t * Real.sin a := by
        rw [integral_sin_abs_zero_pi, abs_of_nonneg (by positivity : 0 ≤ 4 * t * Real.sin a)]
        ring
  rw [integral_congr hinner]
  have hnonneg (a : ℝ) (ha : a ∈ Set.uIcc (0 : ℝ) Real.pi) : 0 ≤ Real.sin a := by
    apply Real.sin_nonneg_of_mem_Icc
    simpa [Set.uIcc_of_le Real.pi_pos.le] using ha
  rw [integral_const_mul, integral_sin_zero_pi]
  field_simp [Real.pi_ne_zero]
  ring

end LargestTypicalDegrees


namespace LargestTypicalDegrees

/-- The second moment of `2t cos A` for a uniform angle on `[0,π]`. -/
theorem reference_cos_second_moment (t : ℝ) :
    (1 / Real.pi) * ∫ a in 0..Real.pi, (2 * t * Real.cos a) ^ 2 = 2 * t ^ 2 := by
  calc
    _ = (1 / Real.pi) * (4 * t ^ 2 * ∫ a in 0..Real.pi, Real.cos a ^ 2) := by
      congr 1
      rw [← integral_const_mul]
      apply integral_congr
      intro a ha
      ring
    _ = _ := by
      rw [integral_cos_sq_zero_pi]
      field_simp [Real.pi_ne_zero]
      ring

/-- The second moment in the product coordinates of the reference computation. -/
theorem reference_sin_product_second_moment (t : ℝ) :
    (1 / Real.pi ^ 2) * ∫ a in 0..Real.pi, ∫ b in 0..Real.pi,
      (4 * t * Real.sin a * Real.sin b) ^ 2 = 4 * t ^ 2 := by
  have hinner (a : ℝ) : (∫ b in 0..Real.pi, (4 * t * Real.sin a * Real.sin b) ^ 2) =
      (16 * t ^ 2 * Real.sin a ^ 2) * (Real.pi / 2) := by
    calc
      _ = ∫ b in 0..Real.pi,
          (16 * t ^ 2 * Real.sin a ^ 2) * Real.sin b ^ 2 := by
        apply integral_congr
        intro b hb
        ring
      _ = _ := by rw [integral_const_mul, integral_sin_sq_zero_pi]
  rw [integral_congr (fun a ha => hinner a)]
  calc
    _ = (1 / Real.pi ^ 2) * ((16 * t ^ 2 * (Real.pi / 2)) *
        ∫ a in 0..Real.pi, Real.sin a ^ 2) := by
      congr 1
      rw [← integral_const_mul]
      apply integral_congr
      intro a ha
      ring
    _ = _ := by
      rw [integral_sin_sq_zero_pi]
      field_simp [Real.pi_ne_zero]
      ring

/-- Normalized form of Mathlib's exact logarithmic sine integral. -/
theorem angleAverage_log_sin :
    (1 / Real.pi) * ∫ x in 0..Real.pi, Real.log (Real.sin x) = -Real.log 2 := by
  rw [integral_log_sin_zero_pi]
  field_simp [Real.pi_ne_zero]

end LargestTypicalDegrees


namespace LargestTypicalDegrees

/-- A cosine moment of `log sin`, computed from the fundamental theorem of
calculus applied to `sin (2x) * log (sin x)`. -/
theorem integral_cos_two_mul_log_sin :
    (∫ x in 0..Real.pi, Real.cos (2 * x) * Real.log (Real.sin x)) =
      -Real.pi / 2 := by
  let F : ℝ → ℝ := fun x => Real.sin (2 * x) * Real.log (Real.sin x)
  let F' : ℝ → ℝ := fun x =>
    2 * Real.cos (2 * x) * Real.log (Real.sin x) + 2 * Real.cos x ^ 2
  have hcont : ContinuousOn F (Set.Icc 0 Real.pi) := by
    apply Continuous.continuousOn
    have hc : Continuous (fun x : ℝ =>
        2 * Real.cos x * (Real.sin x * Real.log (Real.sin x))) :=
      (continuous_const.mul continuous_cos).mul continuous_sin.mul_log
    apply hc.congr
    intro x
    dsimp [F]
    rw [Real.sin_two_mul]
    ring
  have hderiv : ∀ x ∈ Set.Ioo 0 Real.pi, HasDerivAt F (F' x) x := by
    intro x hx
    have hs : Real.sin x ≠ 0 := (Real.sin_pos_of_mem_Ioo hx).ne'
    have hsin2 : HasDerivAt (fun y : ℝ => Real.sin (2 * y))
        (2 * Real.cos (2 * x)) x := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul (2 : ℝ))
    have hprod := hsin2.mul ((Real.hasDerivAt_sin x).log hs)
    have heq : 2 * Real.cos (2 * x) * Real.log (Real.sin x) +
        Real.sin (2 * x) * (Real.cos x / Real.sin x) =
        2 * Real.cos (2 * x) * Real.log (Real.sin x) + 2 * Real.cos x ^ 2 := by
      rw [Real.sin_two_mul]
      field_simp [hs]
    dsimp [F, F']
    rw [← heq]
    exact hprod
  have hcoslog : IntervalIntegrable
      (fun x => Real.cos (2 * x) * Real.log (Real.sin x)) MeasureTheory.volume 0 Real.pi := by
    have h := (intervalIntegrable_log_sin (a := (0 : ℝ)) (b := Real.pi)).mul_continuousOn
      (g := fun x => Real.cos (2 * x)) (by fun_prop)
    simpa [Function.comp_def, mul_comm] using h
  have hfirst : IntervalIntegrable
      (fun x => 2 * Real.cos (2 * x) * Real.log (Real.sin x))
      MeasureTheory.volume 0 Real.pi := by
    simpa [mul_assoc] using hcoslog.const_mul (2 : ℝ)
  have hsecond : IntervalIntegrable (fun x => 2 * Real.cos x ^ 2)
      MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hint : IntervalIntegrable F' MeasureTheory.volume 0 Real.pi := hfirst.add hsecond
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := F) (f' := F') Real.pi_pos.le hcont hderiv hint
  dsimp [F, F'] at hftc
  simp only [mul_zero, Real.sin_zero, Real.sin_two_pi, zero_mul, sub_zero] at hftc
  rw [integral_add hfirst hsecond, show (fun x =>
      2 * Real.cos (2 * x) * Real.log (Real.sin x)) =
      (fun x => 2 * (Real.cos (2 * x) * Real.log (Real.sin x))) by
        funext x; ring,
    integral_const_mul, show (fun x => 2 * Real.cos x ^ 2) =
      (fun x => 2 * (Real.cos x ^ 2)) by funext x; ring, integral_const_mul,
    integral_cos_sq_zero_pi] at hftc
  linarith

/-- The exact sine-squared logarithmic moment used in the third reference
moment. -/
theorem integral_sin_sq_log_sin :
    (∫ x in 0..Real.pi, Real.sin x ^ 2 * Real.log (Real.sin x)) =
      Real.pi * (1 / 4 - Real.log 2 / 2) := by
  have hcoslog : IntervalIntegrable
      (fun x => Real.cos (2 * x) * Real.log (Real.sin x)) MeasureTheory.volume 0 Real.pi := by
    have h := (intervalIntegrable_log_sin (a := (0 : ℝ)) (b := Real.pi)).mul_continuousOn
      (g := fun x => Real.cos (2 * x)) (by fun_prop)
    simpa [Function.comp_def, mul_comm] using h
  have hlog : IntervalIntegrable (fun x => Real.log (Real.sin x))
      MeasureTheory.volume 0 Real.pi := by
    simpa [Function.comp_def] using
      (intervalIntegrable_log_sin (a := (0 : ℝ)) (b := Real.pi))
  have hrewrite : (fun x => Real.sin x ^ 2 * Real.log (Real.sin x)) =
      (fun x => (1 / 2 : ℝ) * Real.log (Real.sin x) -
        (1 / 2 : ℝ) * (Real.cos (2 * x) * Real.log (Real.sin x))) := by
    funext x
    have htrig := Real.sin_sq_add_cos_sq x
    have hcos := Real.cos_two_mul x
    have hsq : Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2 := by nlinarith
    rw [hsq]
    ring
  rw [hrewrite, integral_sub (hlog.const_mul _) (hcoslog.const_mul _),
    integral_const_mul, integral_const_mul, integral_log_sin_zero_pi,
    integral_cos_two_mul_log_sin]
  field_simp [Real.pi_ne_zero]
  ring

/-- Normalized sine-squared logarithmic moment. -/
theorem angleAverage_sin_sq_log_sin :
    (1 / Real.pi) * ∫ x in 0..Real.pi, Real.sin x ^ 2 * Real.log (Real.sin x) =
      1 / 4 - Real.log 2 / 2 := by
  rw [integral_sin_sq_log_sin]
  field_simp [Real.pi_ne_zero]

end LargestTypicalDegrees


namespace LargestTypicalDegrees

/-- The logarithmic second moment in product coordinates.  The logarithm is
written without absolute values; on `[0,π]` this agrees with the absolute-value
form, since both sines are nonnegative. -/
theorem reference_sin_product_log_moment_noAbs (t : ℝ) :
    (1 / Real.pi ^ 2) * ∫ a in 0..Real.pi, ∫ b in 0..Real.pi,
      (4 * t * Real.sin a * Real.sin b) ^ 2 *
        Real.log (4 * Real.sin a * Real.sin b) = 4 * t ^ 2 := by
  have hsin_ne_zero_ae : Real.sin ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℝ := by
    apply Real.analyticOnNhd_sin.preimage_zero_mem_codiscrete (x := Real.pi / 2)
    simp
  have hsqlog : IntervalIntegrable (fun x => Real.sin x ^ 2 * Real.log (Real.sin x))
      MeasureTheory.volume 0 Real.pi := by
    have h := (intervalIntegrable_log_sin (a := (0 : ℝ)) (b := Real.pi)).mul_continuousOn
      (g := fun x => Real.sin x ^ 2) (by fun_prop)
    simpa [Function.comp_def, mul_comm, pow_two] using h
  have hsquare (C : ℝ) : IntervalIntegrable (fun x => C * Real.sin x ^ 2)
      MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hinner (a : ℝ) (ha : Real.sin a ≠ 0) :
      (∫ b in 0..Real.pi, (4 * t * Real.sin a * Real.sin b) ^ 2 *
        Real.log (4 * Real.sin a * Real.sin b)) =
        (16 * t ^ 2 * Real.sin a ^ 2) *
          ((Real.log 4 + Real.log (Real.sin a)) * (Real.pi / 2) +
            Real.pi * (1 / 4 - Real.log 2 / 2)) := by
    calc
      _ = ∫ b in 0..Real.pi, (16 * t ^ 2 * Real.sin a ^ 2) *
          ((Real.log 4 + Real.log (Real.sin a)) * Real.sin b ^ 2 +
            Real.sin b ^ 2 * Real.log (Real.sin b)) := by
        apply integral_congr_codiscreteWithin
        apply Filter.codiscreteWithin_mono (by tauto : Ι 0 Real.pi ⊆ Set.univ)
        filter_upwards [hsin_ne_zero_ae] with b hb
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff] at hb
        rw [Real.log_mul (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) ha) hb,
          Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) ha]
        ring
      _ = (16 * t ^ 2 * Real.sin a ^ 2) *
          ((Real.log 4 + Real.log (Real.sin a)) *
              (∫ b in 0..Real.pi, Real.sin b ^ 2) +
            ∫ b in 0..Real.pi, Real.sin b ^ 2 * Real.log (Real.sin b)) := by
        rw [integral_const_mul, integral_add, integral_const_mul]
        · apply Continuous.intervalIntegrable
          fun_prop
        · exact hsqlog
      _ = _ := by rw [integral_sin_sq_zero_pi, integral_sin_sq_log_sin]
  calc
    _ = (1 / Real.pi ^ 2) * ∫ a in 0..Real.pi,
        (16 * t ^ 2) * ((Real.log 4 * (Real.pi / 2) +
            Real.pi * (1 / 4 - Real.log 2 / 2)) * Real.sin a ^ 2 +
          (Real.pi / 2) * (Real.sin a ^ 2 * Real.log (Real.sin a))) := by
      congr 1
      apply integral_congr_codiscreteWithin
      apply Filter.codiscreteWithin_mono (by tauto : Ι 0 Real.pi ⊆ Set.univ)
      filter_upwards [hsin_ne_zero_ae] with a ha
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff] at ha
      rw [hinner a ha]
      ring
    _ = (1 / Real.pi ^ 2) * (16 * t ^ 2) *
        ((Real.log 4 * (Real.pi / 2) + Real.pi * (1 / 4 - Real.log 2 / 2)) *
            (∫ a in 0..Real.pi, Real.sin a ^ 2) +
          (Real.pi / 2) * ∫ a in 0..Real.pi,
            Real.sin a ^ 2 * Real.log (Real.sin a)) := by
      rw [integral_const_mul, integral_add (hsquare _) (hsqlog.const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    _ = _ := by
      rw [integral_sin_sq_zero_pi, integral_sin_sq_log_sin]
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [hlog4]
      field_simp [Real.pi_ne_zero]
      ring

/-- The absolute-value form of the logarithmic second moment in product
coordinates. -/
theorem reference_sin_product_log_moment (t : ℝ) :
    (1 / Real.pi ^ 2) * ∫ a in 0..Real.pi, ∫ b in 0..Real.pi,
      (4 * t * Real.sin a * Real.sin b) ^ 2 *
        Real.log |4 * Real.sin a * Real.sin b| = 4 * t ^ 2 := by
  rw [← reference_sin_product_log_moment_noAbs t]
  congr 1
  apply integral_congr
  intro a ha
  apply integral_congr
  intro b hb
  have ha0 : 0 ≤ Real.sin a := by
    apply Real.sin_nonneg_of_mem_Icc
    simpa [Set.uIcc_of_le Real.pi_pos.le] using ha
  have hb0 : 0 ≤ Real.sin b := by
    apply Real.sin_nonneg_of_mem_Icc
    simpa [Set.uIcc_of_le Real.pi_pos.le] using hb
  change (4 * t * Real.sin a * Real.sin b) ^ 2 *
      Real.log |4 * Real.sin a * Real.sin b| = _
  rw [abs_of_nonneg (by positivity : 0 ≤ 4 * Real.sin a * Real.sin b)]

end LargestTypicalDegrees
