/-
Integration by parts for the quadratic oscillatory phase and tail expansion.
-/
import FresnelLeading

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Primitive used when integrating by parts against `exp (-i*a*x²)`. -/
noncomputable def quadraticPrimitive (a x : ℝ) : ℂ :=
  -Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I) /
    (((2 * a : ℝ) : ℂ) * Complex.I)

lemma hasDerivAt_quadraticPrimitive {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (quadraticPrimitive a)
      ((x : ℂ) * Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)) x := by
  let E : ℝ → ℂ := fun y => Complex.exp (((-(a * y ^ 2) : ℝ) : ℂ) * Complex.I)
  let E' : ℝ → ℂ := fun y => (-(2 * a * y) : ℂ) * Complex.I * E y
  have hE (y : ℝ) : HasDerivAt E (E' y) y := by
    have hp := hasDerivAt_fresnelPhase a y
    have h := (hp.ofReal_comp.mul_const Complex.I).cexp
    convert! h using 1 <;> simp [E, E'] <;> ring
  have h := (hE x).neg.div_const (((2 * a : ℝ) : ℂ) * Complex.I)
  have hne : (((2 * a : ℝ) : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  convert! h using 1
  dsimp [quadraticPrimitive, E', E]
  field_simp [hne, Complex.ofReal_ne_zero.mpr ha.ne']
  push_cast
  ring

lemma intervalIntegral_quadratic_ibp {a l u : ℝ} (ha : 0 < a)
    (U U' : ℝ → ℝ)
    (hU : ∀ x ∈ Set.uIcc l u, HasDerivAt U (U' x) x)
    (hU'cont : ContinuousOn U' (Set.uIcc l u)) :
    (∫ x in l..u, ((x * U x : ℝ) : ℂ) *
        Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)) =
      (U u : ℂ) * quadraticPrimitive a u - (U l : ℂ) * quadraticPrimitive a l -
        ∫ x in l..u, (U' x : ℂ) * quadraticPrimitive a x := by
  let E : ℝ → ℂ := fun x => Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)
  let W : ℝ → ℂ := quadraticPrimitive a
  let W' : ℝ → ℂ := fun x => (x : ℂ) * E x
  have hW (x : ℝ) : HasDerivAt W (W' x) x := hasDerivAt_quadraticPrimitive ha x
  have hUcont : ContinuousOn (fun x => (U x : ℂ)) (Set.uIcc l u) :=
    Complex.continuous_ofReal.comp_continuousOn (HasDerivAt.continuousOn hU)
  have hWcont : ContinuousOn W (Set.uIcc l u) :=
    HasDerivAt.continuousOn (fun x hx => hW x)
  have hU'C : ContinuousOn (fun x => (U' x : ℂ)) (Set.uIcc l u) :=
    Complex.continuous_ofReal.comp_continuousOn hU'cont
  have hW'cont : ContinuousOn W' (Set.uIcc l u) := by
    dsimp [W', E]
    fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hUcont hWcont
    (fun x hx => (hU x (by exact ⟨hx.1.le, hx.2.le⟩)).ofReal_comp)
    (fun x hx => hW x)
    hU'C.intervalIntegrable hW'cont.intervalIntegrable
  apply Eq.trans (intervalIntegral.integral_congr (fun x hx => ?_)) hibp
  dsimp [W', E]
  push_cast
  ring

lemma hasDerivAt_inv_real {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := by
  convert! (hasDerivAt_id x).inv hx using 1 <;> simp [div_eq_mul_inv]

lemma hasDerivAt_inv_cube_real {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => (y ^ 3)⁻¹) (-3 * (x ^ 4)⁻¹) x := by
  have h := ((hasDerivAt_id x).pow 3).inv (pow_ne_zero 3 hx)
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, mul_one] at h
  convert! h using 1 <;> field_simp [hx] <;> ring

lemma integral_inv_four_le {R S : ℝ} (hR : 0 < R) (hRS : R ≤ S) :
    (∫ x in R..S, (x ^ 4)⁻¹) ≤ 1 / (3 * R ^ 3) := by
  have hzero : (0 : ℝ) ∉ Set.uIcc R S := by
    rw [Set.uIcc_of_le hRS]
    intro h
    exact (not_le_of_gt hR) h.1
  have hi : (∫ x in R..S, x ^ (-4 : ℤ)) =
      (S ^ ((-4 : ℤ) + 1) - R ^ ((-4 : ℤ) + 1)) / ((-4 : ℤ) + 1) :=
    integral_zpow (Or.inr ⟨by norm_num, hzero⟩)
  have heq : (∫ x in R..S, (x ^ 4)⁻¹) = ∫ x in R..S, x ^ (-4 : ℤ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    simp [zpow_neg, zpow_natCast]
  rw [heq, hi]
  norm_num only [Int.reduceNeg, Int.cast_neg, Int.cast_ofNat, neg_add_rev]
  have hS : 0 < S := hR.trans_le hRS
  have hnonneg : 0 ≤ (S ^ 3)⁻¹ := by positivity
  rw [show S ^ (-3 : ℤ) = (S ^ 3)⁻¹ by simp [zpow_neg, zpow_natCast],
    show R ^ (-3 : ℤ) = (R ^ 3)⁻¹ by simp [zpow_neg, zpow_natCast]]
  rw [show ((S ^ 3)⁻¹ - (R ^ 3)⁻¹) / (-3 : ℝ) =
    ((R ^ 3)⁻¹ - (S ^ 3)⁻¹) / 3 by ring]
  calc
    ((R ^ 3)⁻¹ - (S ^ 3)⁻¹) / 3 ≤ (R ^ 3)⁻¹ / 3 := by linarith
    _ = 1 / (3 * R ^ 3) := by ring

lemma intervalIntegral_fresnel_tail_expansion {a R S : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hRS : R ≤ S) :
    (∫ x in R..S, Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((-(a * R ^ 2) : ℝ) : ℂ) * Complex.I) /
          ((((2 * a : ℝ) : ℂ) * Complex.I) * R) -
        Complex.exp (((-(a * S ^ 2) : ℝ) : ℂ) * Complex.I) /
          ((((2 * a : ℝ) : ℂ) * Complex.I) * S) +
        Complex.exp (((-(a * S ^ 2) : ℝ) : ℂ) * Complex.I) /
          ((((2 * a : ℝ) : ℂ) * Complex.I) ^ 2 * S ^ 3) -
        Complex.exp (((-(a * R ^ 2) : ℝ) : ℂ) * Complex.I) /
          ((((2 * a : ℝ) : ℂ) * Complex.I) ^ 2 * R ^ 3) +
        3 * (((2 * a : ℝ) : ℂ) * Complex.I)⁻¹ ^ 2 *
          ∫ x in R..S, ((x ^ 4 : ℝ) : ℂ)⁻¹ *
            Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I) := by
  let c : ℂ := ((2 * a : ℝ) : ℂ) * Complex.I
  let E : ℝ → ℂ := fun x => Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)
  let I1 : ℂ := ∫ x in R..S, ((x ^ 2 : ℝ) : ℂ)⁻¹ * E x
  let I3 : ℂ := ∫ x in R..S, ((x ^ 4 : ℝ) : ℂ)⁻¹ * E x
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  have hxpos (x : ℝ) (hx : x ∈ Set.Icc R S) : 0 < x := hR.trans_le hx.1
  have hI : (∫ x in R..S, E x) = ∫ x in R..S,
      ((x * x⁻¹ : ℝ) : ℂ) * E x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hRS] at hx
    have hx0 := (hxpos x hx).ne'
    push_cast
    field_simp [hx0]
  have hJ : I1 = ∫ x in R..S, ((x * (x ^ 3)⁻¹ : ℝ) : ℂ) * E x := by
    dsimp [I1]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hRS] at hx
    have hx0 := (hxpos x hx).ne'
    push_cast
    field_simp [hx0]
  have h1 := hI.trans (intervalIntegral_quadratic_ibp ha (fun x : ℝ => x⁻¹)
    (fun x : ℝ => -(x ^ 2)⁻¹)
    (fun x hx => by
      rw [Set.uIcc_of_le hRS] at hx
      exact hasDerivAt_inv_real (hxpos x hx).ne')
    (by
      apply ContinuousOn.neg
      apply ContinuousOn.inv₀ (by fun_prop)
      intro x hx
      rw [Set.uIcc_of_le hRS] at hx
      exact pow_ne_zero 2 (hxpos x hx).ne'))
  have h2 := hJ.trans (intervalIntegral_quadratic_ibp ha (fun x : ℝ => (x ^ 3)⁻¹)
    (fun x : ℝ => -3 * (x ^ 4)⁻¹)
    (fun x hx => by
      rw [Set.uIcc_of_le hRS] at hx
      exact hasDerivAt_inv_cube_real (hxpos x hx).ne')
    (by
      apply ContinuousOn.const_mul
      apply ContinuousOn.inv₀ (by fun_prop)
      intro x hx
      rw [Set.uIcc_of_le hRS] at hx
      exact pow_ne_zero 4 (hxpos x hx).ne'))
  have hrem1 : (∫ x in R..S, (-(x ^ 2)⁻¹ : ℂ) * quadraticPrimitive a x) = c⁻¹ * I1 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [quadraticPrimitive, c, E, I1]
    field_simp [hc]
    push_cast
    ring
  have hrem2 : (∫ x in R..S, (-3 * (x ^ 4)⁻¹ : ℂ) * quadraticPrimitive a x) =
      3 * c⁻¹ * I3 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [quadraticPrimitive, c, E, I3]
    field_simp [hc]
    push_cast
    ring
  have hb1 (x : ℝ) : (x⁻¹ : ℂ) * quadraticPrimitive a x = -E x / (c * x) := by
    dsimp [quadraticPrimitive, c, E]
    by_cases hx : x = 0
    · subst x; simp
    · field_simp [hc, hx]
  have hb2 (x : ℝ) : ((x ^ 3)⁻¹ : ℂ) * quadraticPrimitive a x = -E x / (c * x ^ 3) := by
    dsimp [quadraticPrimitive, c, E]
    by_cases hx : x = 0
    · subst x; simp
    · field_simp [hc, hx]
  push_cast at h1 h2 hrem1 hrem2
  rw [hb1, hb1, hrem1] at h1
  rw [hb2, hb2, hrem2] at h2
  change (∫ x in R..S, E x) = E R / (c * R) - E S / (c * S) +
    E S / (c ^ 2 * S ^ 3) - E R / (c ^ 2 * R ^ 3) + 3 * c⁻¹ ^ 2 * I3
  dsimp [c, E, I1, I3] at *
  linear_combination h1 - c⁻¹ * h2

lemma norm_intervalIntegral_inv_four_exp_le {a R S : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hRS : R ≤ S) :
    ‖∫ x in R..S, ((x ^ 4 : ℝ) : ℂ)⁻¹ *
      Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / (3 * R ^ 3) := by
  calc
    ‖∫ x in R..S, ((x ^ 4 : ℝ) : ℂ)⁻¹ *
        Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)‖ ≤
        ∫ x in R..S, ‖((x ^ 4 : ℝ) : ℂ)⁻¹ *
          Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hRS
    _ = ∫ x in R..S, (x ^ 4)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hRS] at hx
      have hx0 : 0 ≤ x := hR.le.trans hx.1
      change ‖((x ^ 4 : ℝ) : ℂ)⁻¹ *
        Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)‖ = (x ^ 4)⁻¹
      rw [Complex.ofReal_pow, norm_mul, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hx0, Complex.norm_exp_ofReal_mul_I, mul_one]
    _ ≤ 1 / (3 * R ^ 3) := integral_inv_four_le hR hRS

lemma norm_intervalIntegral_fresnel_tail_sub_main_le {a R S : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hS : 0 < S) (hRS : R ≤ S) :
    ‖(∫ x in R..S, Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)) -
        Complex.exp (((-(a * R ^ 2) : ℝ) : ℂ) * Complex.I) /
          ((((2 * a : ℝ) : ℂ) * Complex.I) * R)‖ ≤
      2 / (a ^ 2 * R ^ 3) + 1 / (2 * a * S) + 1 / (4 * a ^ 2 * S ^ 3) := by
  let c : ℂ := ((2 * a : ℝ) : ℂ) * Complex.I
  let E : ℝ → ℂ := fun x => Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)
  let I3 : ℂ := ∫ x in R..S, ((x ^ 4 : ℝ) : ℂ)⁻¹ * E x
  have hc : ‖c‖ = 2 * a := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * a),
      Complex.norm_I, mul_one]
  have hI3 : ‖I3‖ ≤ 1 / (3 * R ^ 3) := norm_intervalIntegral_inv_four_exp_le ha hR hRS
  rw [intervalIntegral_fresnel_tail_expansion ha hR hRS]
  change ‖E R / (c * R) - E S / (c * S) + E S / (c ^ 2 * S ^ 3) -
    E R / (c ^ 2 * R ^ 3) + 3 * c⁻¹ ^ 2 * I3 - E R / (c * R)‖ ≤ _
  rw [show E R / (c * R) - E S / (c * S) + E S / (c ^ 2 * S ^ 3) -
    E R / (c ^ 2 * R ^ 3) + 3 * c⁻¹ ^ 2 * I3 - E R / (c * R) =
    (-E S / (c * S)) + (E S / (c ^ 2 * S ^ 3)) +
      (-E R / (c ^ 2 * R ^ 3)) + 3 * c⁻¹ ^ 2 * I3 by ring]
  have htri := (norm_add_le ((-E S / (c * S)) + (E S / (c ^ 2 * S ^ 3)) +
    (-E R / (c ^ 2 * R ^ 3))) (3 * c⁻¹ ^ 2 * I3)).trans
    (add_le_add ((norm_add_le ((-E S / (c * S)) + (E S / (c ^ 2 * S ^ 3)))
      (-E R / (c ^ 2 * R ^ 3))).trans
      (add_le_add (norm_add_le (-E S / (c * S)) (E S / (c ^ 2 * S ^ 3))) le_rfl)) le_rfl)
  apply htri.trans
  have hES : ‖E S‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hER : ‖E R‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hterm1 : ‖-E S / (c * S)‖ = 1 / (2 * a * S) := by
    rw [norm_div, norm_neg, hES, norm_mul, hc, Complex.norm_real,
      Real.norm_of_nonneg hS.le]
  have hterm2 : ‖E S / (c ^ 2 * S ^ 3)‖ = 1 / (4 * a ^ 2 * S ^ 3) := by
    rw [norm_div, hES, norm_mul]
    simp only [norm_pow, hc, Complex.norm_real, Real.norm_of_nonneg hS.le]
    ring
  have hterm3 : ‖-E R / (c ^ 2 * R ^ 3)‖ = 1 / (4 * a ^ 2 * R ^ 3) := by
    rw [norm_div, norm_neg, hER, norm_mul]
    simp only [norm_pow, hc, Complex.norm_real, Real.norm_of_nonneg hR.le]
    ring
  rw [hterm1, hterm2, hterm3]
  have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  have hD : ‖3 * c⁻¹ ^ 2 * I3‖ ≤ 1 / (4 * a ^ 2 * R ^ 3) := by
    simp only [norm_mul, norm_pow, norm_inv, hc, h3]
    calc
      3 * (2 * a)⁻¹ ^ 2 * ‖I3‖ ≤ 3 * (2 * a)⁻¹ ^ 2 * (1 / (3 * R ^ 3)) := by
        exact mul_le_mul_of_nonneg_left hI3 (by positivity)
      _ = 1 / (4 * a ^ 2 * R ^ 3) := by
        field_simp [ne_of_gt ha, ne_of_gt hR]
        ring
  have hR0 : 0 < a ^ 2 * R ^ 3 := by positivity
  calc
    1 / (2 * a * S) + 1 / (4 * a ^ 2 * S ^ 3) + 1 / (4 * a ^ 2 * R ^ 3) +
        ‖3 * c⁻¹ ^ 2 * I3‖ ≤
      1 / (2 * a * S) + 1 / (4 * a ^ 2 * S ^ 3) + 1 / (4 * a ^ 2 * R ^ 3) +
        1 / (4 * a ^ 2 * R ^ 3) := add_le_add le_rfl hD
    _ ≤ 2 / (a ^ 2 * R ^ 3) + 1 / (2 * a * S) + 1 / (4 * a ^ 2 * S ^ 3) := by
      have hInv : 0 ≤ 1 / (a ^ 2 * R ^ 3) := by positivity
      ring_nf
      have hInv' : 0 ≤ a⁻¹ ^ 2 * R⁻¹ ^ 3 := by positivity
      nlinarith

/-- The improper Fresnel tail, after its exact first boundary term, has a
quadratic-in-`1/a` remainder. -/
theorem norm_fresnelImproper_tail_sub_main_le {a R : ℝ}
    (ha : 0 < a) (hR : 0 < R) :
    ‖(fresnelImproper a - fresnelPartial a R) -
        Complex.exp (((-(a * R ^ 2) : ℝ) : ℂ) * Complex.I) /
          ((((2 * a : ℝ) : ℂ) * Complex.I) * R)‖ ≤ 2 / (a ^ 2 * R ^ 3) := by
  let E : ℝ → ℂ := fun x => Complex.exp (((-(a * x ^ 2) : ℝ) : ℂ) * Complex.I)
  let K : ℝ := 2 / (a ^ 2 * R ^ 3)
  let A : ℝ → ℝ := fun S => 1 / (2 * a * S)
  let B : ℝ → ℝ := fun S => 1 / (4 * a ^ 2 * S ^ 3)
  have hlim : Tendsto (fun S : ℝ => (∫ x in R..S, E x) -
      Complex.exp (((-(a * R ^ 2) : ℝ) : ℂ) * Complex.I) /
        ((((2 * a : ℝ) : ℂ) * Complex.I) * R)) atTop
      (𝓝 ((fresnelImproper a - fresnelPartial a R) -
        Complex.exp (((-(a * R ^ 2) : ℝ) : ℂ) * Complex.I) /
          ((((2 * a : ℝ) : ℂ) * Complex.I) * R))) := by
    have h := (tendsto_fresnelPartial ha).sub_const (fresnelPartial a R)
    have h' := h.sub_const (Complex.exp (((-(a * R ^ 2) : ℝ) : ℂ) * Complex.I) /
      ((((2 * a : ℝ) : ℂ) * Complex.I) * R))
    apply h'.congr'
    filter_upwards [eventually_ge_atTop R] with S hRS
    rw [← fresnelPartial_sub hRS]
  have hA : Tendsto A atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.const_mul (1 / (2 * a) : ℝ)
    convert h using 1
    · funext S
      dsimp [A]
      field_simp
    · simp
  have hB : Tendsto B atTop (𝓝 0) := by
    have hpow : Tendsto (fun S : ℝ => S ^ 3) atTop atTop := tendsto_pow_atTop (by norm_num)
    have h := hpow.const_mul_atTop (by positivity : 0 < 4 * a ^ 2)
    exact h.const_div_atTop 1
  have hright : Tendsto (fun S => K + A S + B S) atTop (𝓝 K) := by
    convert (tendsto_const_nhds.add hA).add hB using 1 <;> simp [K]
  apply le_of_tendsto_of_tendsto hlim.norm hright
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (0 : ℝ)] with S hRS hS
  exact norm_intervalIntegral_fresnel_tail_sub_main_le ha hR hS hRS

end LargestTypicalDegrees
