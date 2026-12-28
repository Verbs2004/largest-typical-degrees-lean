/-
Gaussian value and leading asymptotic of the improper Fresnel integral.
-/
import FresnelError

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Exact value of the ordinary improper Fresnel integral, as the principal
half-power `(π / (a i))^(1/2) / 2`. -/
theorem fresnelImproper_eq_gaussian {a : ℝ} (ha : 0 < a) :
    fresnelImproper a = ((Real.pi : ℂ) / ((a : ℂ) * Complex.I)) ^ (1 / 2 : ℂ) / 2 := by
  let e : ℕ → ℝ := fun n => (((n + 1 : ℕ) : ℝ))⁻¹
  have hepos (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he0 : Tendsto e atTop (𝓝 0) := by
    have hcast : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h := tendsto_inv_atTop_zero.comp hcast
    simpa only [e, Function.comp_def] using h
  let b : ℕ → ℂ := fun n => (e n : ℂ) + (a : ℂ) * Complex.I
  let z : ℂ := (Real.pi : ℂ) / ((a : ℂ) * Complex.I)
  have hb : Tendsto b atTop (𝓝 ((a : ℂ) * Complex.I)) := by
    have h := he0.ofReal.add_const ((a : ℂ) * Complex.I)
    simpa only [b, Complex.ofReal_zero, zero_add] using h
  have hb0 : (a : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') Complex.I_ne_zero
  have hq : Tendsto (fun n => (Real.pi : ℂ) / b n) atTop (𝓝 z) := by
    exact tendsto_const_nhds.div hb hb0
  have hz : z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    dsimp [z]
    rw [Complex.div_im]
    simp [Complex.normSq_mul, Complex.normSq_ofReal, ha.ne', Real.pi_ne_zero]
  have hpow : Tendsto (fun n => ((Real.pi : ℂ) / b n) ^ (1 / 2 : ℂ)) atTop
      (𝓝 (z ^ (1 / 2 : ℂ))) := hq.cpow tendsto_const_nhds hz
  have hgauss : Tendsto (fun n => ∫ x in Set.Ioi (0 : ℝ),
      Complex.exp (-b n * (x : ℂ) ^ 2)) atTop (𝓝 (z ^ (1 / 2 : ℂ) / 2)) := by
    have hdiv := hpow.div_const 2
    apply hdiv.congr'
    filter_upwards [] with n
    have hbn : 0 < (b n).re := by dsimp [b]; simp [hepos n]
    exact (integral_gaussian_complex_Ioi hbn).symm
  have hfirst : Tendsto (fun n => 16 * e n / (a * Real.sqrt a)) atTop (𝓝 0) := by
    have h := he0.const_mul (16 / (a * Real.sqrt a))
    convert h using 1
    · funext n
      ring
    · simp
  have hsqrt : Tendsto (fun n => Real.sqrt (e n)) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp he0
    simpa only [Function.comp_def, Real.sqrt_zero] using h
  have hsecond : Tendsto (fun n =>
      (2 * e n / a) * Real.sqrt (Real.pi / e n)) atTop (𝓝 0) := by
    have h := hsqrt.const_mul (2 * Real.sqrt Real.pi / a)
    have heq : (fun n => (2 * e n / a) * Real.sqrt (Real.pi / e n)) =
        (fun n => (2 * Real.sqrt Real.pi / a) * Real.sqrt (e n)) := by
      funext n
      rw [Real.sqrt_div Real.pi_pos.le]
      have hse : 0 < Real.sqrt (e n) := Real.sqrt_pos.2 (hepos n)
      have hsq : Real.sqrt (e n) ^ 2 = e n := Real.sq_sqrt (hepos n).le
      field_simp [ne_of_gt ha, ne_of_gt hse]
      nlinarith
    rw [heq]
    simpa using h
  have hbound0 : Tendsto (fun n => 16 * e n / (a * Real.sqrt a) +
      (2 * e n / a) * Real.sqrt (Real.pi / e n)) atTop (𝓝 0) := by
    convert hfirst.add hsecond using 1 <;> simp
  have hdiff : Tendsto (fun n => (∫ x in Set.Ioi (0 : ℝ),
      Complex.exp (-b n * (x : ℂ) ^ 2)) - fresnelImproper a) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun n => norm_nonneg _)
    · intro n
      exact norm_gaussian_sub_fresnelImproper_le ha (hepos n)
    · exact hbound0
  have htoL : Tendsto (fun n => ∫ x in Set.Ioi (0 : ℝ),
      Complex.exp (-b n * (x : ℂ) ^ 2)) atTop (𝓝 (fresnelImproper a)) := by
    have h := hdiff.add_const (fresnelImproper a)
    simpa only [sub_add_cancel, zero_add] using h
  have heq := tendsto_nhds_unique htoL hgauss
  exact heq

/-- Elementary polar form of the Fresnel value. -/
theorem fresnelImproper_eq_polar {a : ℝ} (ha : 0 < a) :
    fresnelImproper a = (Real.sqrt (Real.pi / a) : ℂ) / 2 *
      Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) := by
  rw [fresnelImproper_eq_gaussian ha]
  let z : ℂ := (Real.pi : ℂ) / ((a : ℂ) * Complex.I)
  have hz : z = (Real.pi / a : ℝ) * (-Complex.I) := by
    dsimp [z]
    field_simp [Complex.ofReal_ne_zero.mpr ha.ne', Complex.I_ne_zero]
    rw [Complex.I_sq]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
  have hnorm : ‖z‖ = Real.pi / a := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos Real.pi_pos ha).le,
      norm_neg, Complex.norm_I, mul_one]
  have harg : z.arg = -(Real.pi / 2) := by
    rw [hz, Complex.arg_real_mul _ (div_pos Real.pi_pos ha), Complex.arg_neg_I]
  change z ^ (1 / 2 : ℂ) / 2 = _
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.cpow_ofReal,
    hnorm, harg]
  rw [show -(Real.pi / 2) * (1 / 2 : ℝ) = -(Real.pi / 4) by ring]
  rw [← Real.sqrt_eq_rpow, Complex.exp_ofReal_mul_I]
  push_cast
  ring

end LargestTypicalDegrees
