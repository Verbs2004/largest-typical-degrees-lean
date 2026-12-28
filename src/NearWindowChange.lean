/- Exact angle-average identities used by the discrete first variation. -/
import EndpointBounds
import ContinuumPotential

open scoped BigOperators Topology Real
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- Normalized average over an angle uniformly distributed on `[0,π]`. -/
noncomputable def angleAverage (F : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ θ in 0..Real.pi, F θ

@[simp] theorem angleAverage_const (c : ℝ) : angleAverage (fun _ => c) = c := by
  unfold angleAverage
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

/-- Logarithms of real affine changes of `cos` are interval integrable. -/
theorem intervalIntegrable_log_affine_cos (a b c d : ℝ) :
    IntervalIntegrable (fun θ => Real.log |a - b * Real.cos θ|) volume c d := by
  have h : MeromorphicOn (fun θ : ℝ => a - b * Real.cos θ) (Set.uIcc c d) :=
    (analyticOnNhd_const.sub (analyticOnNhd_const.mul Real.analyticOnNhd_cos)).meromorphicOn
  simpa only [Real.norm_eq_abs, Real.log_abs] using h.intervalIntegrable_log_norm

/-- Folding the full circle at `π` gives twice the half-circle integral. -/
theorem integral_log_affine_cos_full_eq_two_half (a b : ℝ) :
    (∫ θ in 0..2 * Real.pi, Real.log |a - b * Real.cos θ|) =
      2 * ∫ θ in 0..Real.pi, Real.log |a - b * Real.cos θ| := by
  let g : ℝ → ℝ := fun θ => Real.log |a - b * Real.cos θ|
  have hfull : IntervalIntegrable g volume 0 (2 * Real.pi) :=
    intervalIntegrable_log_affine_cos a b 0 (2 * Real.pi)
  have h0 : (0 : ℝ) ∈ Set.uIcc 0 (2 * Real.pi) := by
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact ⟨le_rfl, by positivity⟩
  have hπ : Real.pi ∈ Set.uIcc 0 (2 * Real.pi) := by
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have h2π : 2 * Real.pi ∈ Set.uIcc 0 (2 * Real.pi) := by
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact ⟨by positivity, le_rfl⟩
  have h01 : IntervalIntegrable g volume 0 Real.pi :=
    hfull.mono (Set.uIcc_subset_uIcc h0 hπ) le_rfl
  have h12 : IntervalIntegrable g volume Real.pi (2 * Real.pi) :=
    hfull.mono (Set.uIcc_subset_uIcc hπ h2π) le_rfl
  have hadd := intervalIntegral.integral_add_adjacent_intervals h01 h12
  have hfold : (∫ θ in 0..Real.pi, g (2 * Real.pi - θ)) =
      ∫ θ in Real.pi..2 * Real.pi, g θ := by
    simpa only [two_mul, sub_zero, add_sub_cancel_left] using
      (intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi) g (2 * Real.pi))
  have hpoint (θ : ℝ) : g (2 * Real.pi - θ) = g θ := by
    simp only [g, Real.cos_two_pi_sub]
  rw [← hadd, ← hfold]
  simp_rw [hpoint]
  ring

/-- The half-circle cosine average is exactly the continuum logarithmic potential. -/
theorem angleAverage_log_cos_eq_potential {t : ℝ} (ht : 0 < t) (i : ℤ) :
    angleAverage (fun θ => Real.log |(i : ℝ) - 2 * t * Real.cos θ|) =
      Real.log t + arcsinePotentialCorrection t (i : ℝ) := by
  have h := integral_log_affine_cos_full_eq_two_half (i : ℝ) (2 * t)
  unfold angleAverage
  rw [← cosineLogAverage_eq_log_add_correction ht (i : ℝ)]
  unfold cosineLogAverage
  rw [h]
  field_simp [Real.pi_ne_zero]

/-- Windowed cosine change of variables.  Only the left endpoint of the
window needs an almost-everywhere argument; interval integrals use `Ioc`. -/
theorem integral_nearWindow_cos_eq_density {t i : ℝ} (ht : 0 < t) :
    (∫ θ in 0..Real.pi,
      if |(i : ℝ) - 2 * t * Real.cos θ| ≤ 2 then
        nearWindowLog i (2 * t * Real.cos θ) else 0) =
      ∫ y in i - 2..i + 2, nearWindowLog i y * scaledArcsineDensity t y := by
  let F : ℝ → ℝ := fun s => if |s| ≤ 2 then |Real.log s| else 0
  let G : ℝ → ℝ := fun y => F (i - y) * scaledArcsineDensity t y
  let H : ℝ → ℝ := fun y => nearWindowLog i y * scaledArcsineDensity t y
  have hcos := integral_cos_eq_scaledArcsine_density (F := F) (t := t) (i := i) ht
  have hleft : (∫ θ in 0..Real.pi,
      if |(i : ℝ) - 2 * t * Real.cos θ| ≤ 2 then
        nearWindowLog i (2 * t * Real.cos θ) else 0) =
      ∫ θ in 0..Real.pi, F (i - 2 * t * Real.cos θ) := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    simp only [F, nearWindowLog]
  rw [hleft, hcos]
  have hsupport : -2 * t ≤ 2 * t := by linarith
  have hwindow : i - 2 ≤ i + 2 := by linarith
  rw [intervalIntegral.integral_of_le hsupport, intervalIntegral.integral_of_le hwindow]
  have houtSupport : ∀ y ∉ Set.Ioc (-2 * t) (2 * t), G y = 0 := by
    intro y hy
    have hy' : y ≤ -2 * t ∨ 2 * t < y := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
      exact hy
    have hu : 2 * t - |y| ≤ 0 := by
      rcases hy' with h | h
      · have ha : 2 * t ≤ |y| := by
          rw [abs_of_neg (by linarith : y < 0)]
          linarith
        linarith
      · have ha : 2 * t < |y| := by
          have h' : -y < -2 * t := by linarith
          by_cases hy0 : 0 ≤ y
          · rw [abs_of_nonneg hy0]
            exact h
          · rw [abs_of_neg (lt_of_not_ge hy0)]
            linarith
        linarith
    simp [G, scaledArcsineDensity_eq_zero_of_nonpos ht hu]
  have hsWhole : (∫ y in Set.Ioc (-2 * t) (2 * t), G y) = ∫ y, G y :=
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero houtSupport
  have hae : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ i - 2 := by
    rw [ae_iff]
    simp
  have houtWindow : ∀ᵐ y ∂(volume : Measure ℝ),
      y ∉ Set.Ioc (i - 2) (i + 2) → G y = 0 := by
    filter_upwards [hae] with y hyne hy
    have hy' : y ≤ i - 2 ∨ i + 2 < y := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
      exact hy
    have hr : 2 < |i - y| := by
      rcases hy' with h | h
      · have hlt : y < i - 2 := lt_of_le_of_ne h hyne
        rw [abs_of_pos (by linarith : 0 < i - y)]
        linarith
      · rw [abs_of_neg (by linarith : i - y < 0)]
        linarith
    simp [G, F, not_le.mpr hr]
  have hwWhole : (∫ y in Set.Ioc (i - 2) (i + 2), G y) = ∫ y, G y :=
    MeasureTheory.setIntegral_eq_integral_of_ae_compl_eq_zero houtWindow
  change (∫ y in Set.Ioc (-2 * t) (2 * t), G y) =
    ∫ y in Set.Ioc (i - 2) (i + 2), H y
  rw [hsWhole, ← hwWhole]
  apply MeasureTheory.setIntegral_congr_ae measurableSet_Ioc
  filter_upwards [] with y hy
  have hr : |i - y| ≤ 2 := by
    rw [abs_le]
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simp [G, H, F, hr, nearWindowLog]

/-- Normalized windowed logarithmic angle average in density coordinates. -/
theorem angleAverage_nearWindowLog_eq_density {t i : ℝ} (ht : 0 < t) :
    angleAverage (fun θ =>
      if |(i : ℝ) - 2 * t * Real.cos θ| ≤ 2 then
        nearWindowLog i (2 * t * Real.cos θ) else 0) =
      (1 / Real.pi) * ∫ y in i - 2..i + 2,
        nearWindowLog i y * scaledArcsineDensity t y := by
  unfold angleAverage
  rw [integral_nearWindow_cos_eq_density ht]

end LargestTypicalDegrees
