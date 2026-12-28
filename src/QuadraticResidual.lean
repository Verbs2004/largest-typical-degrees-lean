/-
Stationary residual with its explicit nonstationary boundary term.
-/
import QuadraticIntegration

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- The shifted quadratic phase `exp (i*a*(1-x²))`. -/
noncomputable def shiftedExp (a x : ℝ) : ℂ :=
  Complex.exp (((a * (1 - x ^ 2) : ℝ) : ℂ) * Complex.I)

/-- Primitive whose derivative is `x * shiftedExp a x`. -/
noncomputable def shiftedQuadraticPrimitive (a x : ℝ) : ℂ :=
  -shiftedExp a x / (((2 * a : ℝ) : ℂ) * Complex.I)

lemma hasDerivAt_shiftedExp (a x : ℝ) :
    HasDerivAt (shiftedExp a)
      ((-(2 * a * x) : ℂ) * Complex.I * shiftedExp a x) x := by
  have hp : HasDerivAt (fun y : ℝ => a * (1 - y ^ 2)) (-(2 * a * x)) x := by
    have h := (hasDerivAt_pow 2 x).const_mul a |>.const_sub a
    convert! h using 1 <;> ring
  have h := (hp.ofReal_comp.mul_const Complex.I).cexp
  convert! h using 1 <;> simp [shiftedExp] <;> push_cast <;> ring

lemma hasDerivAt_shiftedQuadraticPrimitive {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (shiftedQuadraticPrimitive a) ((x : ℂ) * shiftedExp a x) x := by
  have h := (hasDerivAt_shiftedExp a x).neg.div_const (((2 * a : ℝ) : ℂ) * Complex.I)
  have hne : (((2 * a : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  convert! h using 1
  field_simp [hne, Complex.ofReal_ne_zero.mpr ha.ne']
  push_cast
  ring

lemma intervalIntegral_shiftedQuadratic_ibp {a l u : ℝ} (ha : 0 < a)
    (U U' : ℝ → ℝ)
    (hU : ∀ x ∈ Set.uIcc l u, HasDerivAt U (U' x) x)
    (hU'cont : ContinuousOn U' (Set.uIcc l u)) :
    (∫ x in l..u, ((x * U x : ℝ) : ℂ) * shiftedExp a x) =
      (U u : ℂ) * shiftedQuadraticPrimitive a u -
        (U l : ℂ) * shiftedQuadraticPrimitive a l -
        ∫ x in l..u, (U' x : ℂ) * shiftedQuadraticPrimitive a x := by
  let W : ℝ → ℂ := shiftedQuadraticPrimitive a
  let W' : ℝ → ℂ := fun x => (x : ℂ) * shiftedExp a x
  have hW (x : ℝ) : HasDerivAt W (W' x) x := hasDerivAt_shiftedQuadraticPrimitive ha x
  have hUcont : ContinuousOn (fun x => (U x : ℂ)) (Set.uIcc l u) :=
    Complex.continuous_ofReal.comp_continuousOn (HasDerivAt.continuousOn hU)
  have hWcont : ContinuousOn W (Set.uIcc l u) :=
    HasDerivAt.continuousOn (fun x hx => hW x)
  have hU'C : ContinuousOn (fun x => (U' x : ℂ)) (Set.uIcc l u) :=
    Complex.continuous_ofReal.comp_continuousOn hU'cont
  have hW'cont : ContinuousOn W' (Set.uIcc l u) := by
    exact Complex.continuous_ofReal.continuousOn.mul
      (HasDerivAt.continuousOn (fun x hx => hasDerivAt_shiftedExp a x))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hUcont hWcont
    (fun x hx => (hU x (by exact ⟨hx.1.le, hx.2.le⟩)).ofReal_comp)
    (fun x hx => hW x) hU'C.intervalIntegrable hW'cont.intervalIntegrable
  apply Eq.trans (intervalIntegral.integral_congr (fun x hx => ?_)) hibp
  dsimp [W']
  push_cast
  ring

/-- The finite shifted oscillatory partial integral. -/
noncomputable def shiftedPartial (a R : ℝ) : ℂ := ∫ x in 0..R, shiftedExp a x

lemma shiftedPartial_eq (a R : ℝ) :
    shiftedPartial a R = Complex.exp ((a : ℂ) * Complex.I) * fresnelPartial a R := by
  rw [shiftedPartial, fresnelPartial, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [shiftedExp]
  change Complex.exp (((a * (1 - x ^ 2) : ℝ) : ℂ) * Complex.I) =
    Complex.exp ((a : ℂ) * Complex.I) *
      Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The full shifted Fresnel integral. -/
noncomputable def shiftedImproper (a : ℝ) : ℂ :=
  Complex.exp ((a : ℂ) * Complex.I) * fresnelImproper a

/-- The shifted tail after removing its exact nonstationary boundary term. -/
noncomputable def shiftedTailRemainder (a : ℝ) : ℂ :=
  Complex.exp ((a : ℂ) * Complex.I) *
    ((fresnelImproper a - fresnelPartial a 1) -
      Complex.exp (((-(a * (1 : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I) /
        ((((2 * a : ℝ) : ℂ) * Complex.I) * 1))

lemma norm_shiftedTailRemainder_le {a : ℝ} (ha : 0 < a) :
    ‖shiftedTailRemainder a‖ ≤ 2 / a ^ 2 := by
  rw [shiftedTailRemainder, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa using norm_fresnelImproper_tail_sub_main_le ha (show 0 < (1 : ℝ) by norm_num)

lemma shiftedImproper_eq_partial_add_tail {a : ℝ} (ha : 0 < a) :
    shiftedImproper a = shiftedPartial a 1 +
      ((((2 * a : ℝ) : ℂ) * Complex.I))⁻¹ + shiftedTailRemainder a := by
  let g : ℂ := Complex.exp ((a : ℂ) * Complex.I)
  let c : ℂ := ((2 * a : ℝ) : ℂ) * Complex.I
  let E1 : ℂ := Complex.exp (((-(a * (1 : ℝ) ^ 2) : ℝ) : ℂ) * Complex.I)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  have hgE : g * E1 = 1 := by
    dsimp [g, E1]
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 1
    push_cast
    ring
  rw [shiftedImproper, shiftedPartial_eq]
  change g * fresnelImproper a = g * fresnelPartial a 1 + c⁻¹ +
    shiftedTailRemainder a
  rw [shiftedTailRemainder]
  change g * fresnelImproper a = g * fresnelPartial a 1 + c⁻¹ +
    g * ((fresnelImproper a - fresnelPartial a 1) - E1 / (c * 1))
  have hmain : g * (E1 / (c * 1)) = c⁻¹ := by
    rw [mul_one, ← mul_div_assoc, hgE]
    exact one_div c
  rw [show g * ((fresnelImproper a - fresnelPartial a 1) - E1 / (c * 1)) =
    g * (fresnelImproper a - fresnelPartial a 1) - g * (E1 / (c * 1)) by ring,
    hmain]
  ring

/-- Exact stationary residual expansion.  The boundary coefficient is kept on
the left, so it can be killed in the real part or by `A 1 = 0`. -/
theorem shiftedResidual_expansion {a : ℝ} (ha : 0 < a)
    (A U U' U'' : ℝ → ℝ)
    (hA : ∀ x ∈ Set.uIcc 0 1, A x - 1 = x * U x)
    (hU : ∀ x ∈ Set.uIcc 0 1, HasDerivAt U (U' x) x)
    (hU' : ∀ x ∈ Set.uIcc 0 1, HasDerivAt U' (U'' x) x)
    (hU''cont : ContinuousOn U'' (Set.uIcc 0 1))
    (hU0 : U 0 = 0) :
    (∫ x in 0..1, (A x : ℂ) * shiftedExp a x) - shiftedImproper a +
        (A 1 : ℂ) / (((2 * a : ℝ) : ℂ) * Complex.I) =
      (((2 * a : ℝ) : ℂ) * Complex.I)⁻¹ *
          (∫ x in 0..1, (U' x : ℂ) * shiftedExp a x) - shiftedTailRemainder a := by
  let c : ℂ := ((2 * a : ℝ) : ℂ) * Complex.I
  let Q : ℂ := ∫ x in 0..1, ((x * U x : ℝ) : ℂ) * shiftedExp a x
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  have hcont : ContinuousOn (shiftedExp a) (Set.uIcc 0 1) :=
    HasDerivAt.continuousOn (fun x hx => hasDerivAt_shiftedExp a x)
  have hprod : IntervalIntegrable (fun x => ((x * U x : ℝ) : ℂ) * shiftedExp a x)
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    have hxU : ContinuousOn (fun x => x * U x) (Set.uIcc 0 1) :=
      continuousOn_id.mul (HasDerivAt.continuousOn hU)
    exact (Complex.continuous_ofReal.comp_continuousOn hxU).mul hcont
  have hdecomp : (∫ x in 0..1, (A x : ℂ) * shiftedExp a x) = shiftedPartial a 1 + Q := by
    rw [shiftedPartial]
    change (∫ x in 0..1, (A x : ℂ) * shiftedExp a x) =
      (∫ x in 0..1, shiftedExp a x) + Q
    rw [← intervalIntegral.integral_add hcont.intervalIntegrable hprod]
    apply intervalIntegral.integral_congr
    intro x hx
    have h' : A x = 1 + x * U x := by linarith [hA x hx]
    dsimp [Q]
    rw [h']
    push_cast
    ring
  have hQ : Q = (A 1 - 1 : ℂ) * (-1 / c) +
      c⁻¹ * ∫ x in 0..1, (U' x : ℂ) * shiftedExp a x := by
    have hibp := intervalIntegral_shiftedQuadratic_ibp ha U U' hU
      (HasDerivAt.continuousOn hU')
    have hU1 : U 1 = A 1 - 1 := by
      have h := hA 1 (by simp)
      simp at h
      linarith
    have hrem : (∫ x in 0..1, (U' x : ℂ) * shiftedQuadraticPrimitive a x) =
        -c⁻¹ * ∫ x in 0..1, (U' x : ℂ) * shiftedExp a x := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp [shiftedQuadraticPrimitive, c]
      field_simp [Complex.ofReal_ne_zero.mpr ha.ne', Complex.I_ne_zero]
    have hW1 : shiftedQuadraticPrimitive a 1 = -1 / c := by
      rw [shiftedQuadraticPrimitive, shiftedExp]
      simp [c]
    dsimp [Q]
    rw [hibp, hU1, hU0, hrem, hW1]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]
    push_cast
    ring
  rw [hdecomp, shiftedImproper_eq_partial_add_tail ha, hQ]
  ring

/-- Norm bound for the residual after its exact boundary coefficient. -/
theorem norm_shiftedResidual_add_boundary_le {a : ℝ} (ha : 0 < a)
    (A U U' U'' : ℝ → ℝ) {Amax B : ℝ}
    (hAmax : 0 ≤ Amax) (hB : 0 ≤ B)
    (hA : ∀ x ∈ Set.uIcc 0 1, A x - 1 = x * U x)
    (hU : ∀ x ∈ Set.uIcc 0 1, HasDerivAt U (U' x) x)
    (hU' : ∀ x ∈ Set.uIcc 0 1, HasDerivAt U' (U'' x) x)
    (hU''cont : ContinuousOn U'' (Set.uIcc 0 1))
    (hU0 : U 0 = 0)
    (hUb : ∀ x ∈ Set.uIcc 0 1, |U' x| ≤ Amax)
    (hU'b : ∀ x ∈ Set.uIcc 0 1, |U'' x| ≤ B) :
    ‖(∫ x in 0..1, (A x : ℂ) * shiftedExp a x) - shiftedImproper a +
        (A 1 : ℂ) / (((2 * a : ℝ) : ℂ) * Complex.I)‖ ≤
      (24 * Amax + B) / (2 * a * Real.sqrt (2 * a)) + 2 / a ^ 2 := by
  rw [shiftedResidual_expansion ha A U U' U'' hA hU hU' hU''cont hU0]
  let f : ℝ → ℝ := fun x => a * (1 - x ^ 2)
  let fp : ℝ → ℝ := fun x => -(2 * a * x)
  let fpp : ℝ → ℝ := fun _ => -(2 * a)
  have hf (x : ℝ) : HasDerivAt f (fp x) x := by
    have h := (hasDerivAt_pow 2 x).const_mul a |>.const_sub a
    convert! h using 1 <;> simp [f, fp] <;> ring
  have hfp (x : ℝ) : HasDerivAt fp (fpp x) x := hasDerivAt_fresnelPhase' a x
  have hmain := norm_integral_mul_cexp_le_of_concave_sqrt_abs f fp fpp U' U''
    (show 0 ≤ (1 : ℝ) by norm_num) (show 0 < 2 * a by positivity) hAmax hB
    (fun x hx => hf x) (fun x hx => hfp x) (by dsimp [fpp]; fun_prop)
    (fun x hx => hU' x hx) hU''cont
    (fun x hx => by dsimp [fpp]; linarith) hUb hU'b
  have hmain' : ‖∫ x in 0..1, (U' x : ℂ) * shiftedExp a x‖ ≤
      (24 * Amax + B) / Real.sqrt (2 * a) := by
    simpa only [f, shiftedExp, sub_zero, mul_one] using hmain
  have hc : ‖(((2 * a : ℝ) : ℂ) * Complex.I)‖ = 2 * a := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * a),
      Complex.norm_I, mul_one]
  calc
    ‖(((2 * a : ℝ) : ℂ) * Complex.I)⁻¹ *
        (∫ x in 0..1, (U' x : ℂ) * shiftedExp a x) - shiftedTailRemainder a‖ ≤
      ‖(((2 * a : ℝ) : ℂ) * Complex.I)⁻¹ *
        (∫ x in 0..1, (U' x : ℂ) * shiftedExp a x)‖ + ‖shiftedTailRemainder a‖ :=
      norm_sub_le _ _
    _ ≤ (2 * a)⁻¹ * ((24 * Amax + B) / Real.sqrt (2 * a)) + 2 / a ^ 2 := by
      apply add_le_add _ (norm_shiftedTailRemainder_le ha)
      rw [norm_mul, norm_inv, hc]
      exact mul_le_mul_of_nonneg_left hmain' (by positivity)
    _ = (24 * Amax + B) / (2 * a * Real.sqrt (2 * a)) + 2 / a ^ 2 := by
      field_simp [ne_of_gt ha]

/-- Real and imaginary residual estimates with compactly obtained smoothness
constants.  No formula for the derivative bounds is required. -/
theorem shiftedResidual_re_im_bigO
    (A U U' U'' : ℝ → ℝ)
    (hA : ∀ x ∈ Set.uIcc 0 1, A x - 1 = x * U x)
    (hU : ∀ x ∈ Set.uIcc 0 1, HasDerivAt U (U' x) x)
    (hU' : ∀ x ∈ Set.uIcc 0 1, HasDerivAt U' (U'' x) x)
    (hU''cont : ContinuousOn U'' (Set.uIcc 0 1))
    (hU0 : U 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a →
      |((∫ x in 0..1, (A x : ℂ) * shiftedExp a x) - shiftedImproper a).re| ≤
        C / (a * Real.sqrt a) ∧
      |((∫ x in 0..1, (A x : ℂ) * shiftedExp a x) - shiftedImproper a).im -
        A 1 / (2 * a)| ≤ C / (a * Real.sqrt a) := by
  obtain ⟨Amax, hAmax⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (HasDerivAt.continuousOn hU')
  obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hU''cont
  have hA0 : 0 ≤ Amax := (norm_nonneg _).trans (hAmax 0 (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  let C0 : ℝ := 24 * Amax + B
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  refine ⟨C0 + 2, by positivity, ?_⟩
  intro a ha1
  have ha : 0 < a := zero_lt_one.trans_le ha1
  have hn := norm_shiftedResidual_add_boundary_le ha A U U' U'' hA0 hB0 hA hU hU'
    hU''cont hU0 (fun x hx => by simpa [Real.norm_eq_abs] using hAmax x hx)
    (fun x hx => by simpa [Real.norm_eq_abs] using hB x hx)
  let D : ℂ := (∫ x in 0..1, (A x : ℂ) * shiftedExp a x) - shiftedImproper a
  let R : ℂ := D + (A 1 : ℂ) / (((2 * a : ℝ) : ℂ) * Complex.I)
  have hn' : ‖R‖ ≤ C0 / (2 * a * Real.sqrt (2 * a)) + 2 / a ^ 2 := by
    simpa only [D, R, C0] using hn
  have hsqrt : Real.sqrt a ≤ Real.sqrt (2 * a) := Real.sqrt_le_sqrt (by linarith)
  have hden1 : a * Real.sqrt a ≤ 2 * a * Real.sqrt (2 * a) := by
    have h1 : a * Real.sqrt a ≤ a * Real.sqrt (2 * a) :=
      mul_le_mul_of_nonneg_left hsqrt ha.le
    have h2 : a * Real.sqrt (2 * a) ≤ 2 * a * Real.sqrt (2 * a) := by
      nlinarith [mul_nonneg ha.le (Real.sqrt_nonneg (2 * a))]
    exact h1.trans h2
  have hsa : Real.sqrt a ≤ a := by
    calc
      Real.sqrt a ≤ Real.sqrt (a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = a := Real.sqrt_sq ha.le
  have hden2 : a * Real.sqrt a ≤ a ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hsa ha.le
    nlinarith
  have hK1 : C0 / (2 * a * Real.sqrt (2 * a)) ≤ C0 / (a * Real.sqrt a) :=
    div_le_div_of_nonneg_left hC0 (by positivity) hden1
  have hK2 : 2 / a ^ 2 ≤ 2 / (a * Real.sqrt a) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hden2
  have hK : C0 / (2 * a * Real.sqrt (2 * a)) + 2 / a ^ 2 ≤
      (C0 + 2) / (a * Real.sqrt a) := by
    calc
      C0 / (2 * a * Real.sqrt (2 * a)) + 2 / a ^ 2 ≤
          C0 / (a * Real.sqrt a) + 2 / (a * Real.sqrt a) := add_le_add hK1 hK2
      _ = (C0 + 2) / (a * Real.sqrt a) := by ring
  have hnK : ‖R‖ ≤ (C0 + 2) / (a * Real.sqrt a) := hn'.trans hK
  have hcRe : ((A 1 : ℂ) / (((2 * a : ℝ) : ℂ) * Complex.I)).re = 0 := by
    rw [Complex.div_re]
    simp [Complex.normSq_apply]
  have hcIm : ((A 1 : ℂ) / (((2 * a : ℝ) : ℂ) * Complex.I)).im = -A 1 / (2 * a) := by
    rw [Complex.div_im]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
      add_zero, sub_zero, zero_div]
    field_simp [ne_of_gt ha]
    ring
  have hre : D.re = R.re := by
    dsimp [R]
    rw [hcRe, add_zero]
  have him : D.im - A 1 / (2 * a) = R.im := by
    dsimp [R]
    rw [hcIm]
    ring
  constructor
  · calc
      |D.re| = |R.re| := congrArg abs hre
      _ ≤ ‖R‖ := Complex.abs_re_le_norm _
      _ ≤ (C0 + 2) / (a * Real.sqrt a) := hnK
  · change |D.im - A 1 / (2 * a)| ≤ _
    calc
      |D.im - A 1 / (2 * a)| = |R.im| := congrArg abs him
      _ ≤ ‖R‖ := Complex.abs_im_le_norm _
      _ ≤ (C0 + 2) / (a * Real.sqrt a) := hnK

end LargestTypicalDegrees
