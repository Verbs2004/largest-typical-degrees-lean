/-
Oscillatory Fourier integrals for the actual Bessel functions.
-/
import BesselContour

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- The Jacobi--Anger integral on one full period, specialized from the
arbitrary-circle Laurent coefficient formula. -/
theorem besselJZ_eq_two_pi_integral (n : ℤ) (x : ℝ) :
    (∫ θ in 0..2 * Real.pi,
      Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)) =
      (2 * (Real.pi : ℂ)) * (besselJZ n x : ℂ) := by
  have hpoint (θ : ℝ) :
      deriv (circleMap 0 1) θ •
        (Complex.exp ((x : ℂ) / 2 * (circleMap 0 1 θ - (circleMap 0 1 θ)⁻¹)) *
          (circleMap 0 1 θ) ^ (-n - 1)) =
        Complex.I * Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I) := by
    have hw : circleMap (0 : ℂ) 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
    have hgen : Complex.exp ((x : ℂ) / 2 * (circleMap 0 1 θ - (circleMap 0 1 θ)⁻¹)) =
        Complex.exp ((x * Real.sin θ : ℝ) * Complex.I) := by
      let u : ℂ := circleMap 0 1 θ
      change Complex.exp ((x : ℂ) / 2 * (u - u⁻¹)) = _
      have hu : u = Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [u, circleMap_zero]
      rw [hu]
      rw [show (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
        Complex.exp (-((θ : ℂ) * Complex.I)) by rw [Complex.exp_neg]]
      rw [show Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.cos θ + Complex.sin θ * Complex.I by
        exact Complex.exp_mul_I (θ : ℂ)]
      rw [show Complex.exp (-((θ : ℂ) * Complex.I)) =
        Complex.cos θ - Complex.sin θ * Complex.I by
        rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast
        ring]
      rw [← Complex.ofReal_sin, ← Complex.ofReal_cos]
      push_cast
      congr 1
      ring
    rw [deriv_circleMap, hgen]
    simp only [smul_eq_mul]
    rw [show circleMap (0 : ℂ) 1 θ = Complex.exp ((θ : ℂ) * Complex.I) by
      simp [circleMap_zero]]
    rw [← Complex.exp_int_mul]
    calc
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
          (Complex.exp ((x * Real.sin θ : ℝ) * Complex.I) *
            Complex.exp (((-n - 1 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I))) =
          Complex.I * (Complex.exp ((θ : ℂ) * Complex.I) *
            (Complex.exp ((x * Real.sin θ : ℝ) * Complex.I) *
              Complex.exp (((-n - 1 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)))) := by ring
      _ = Complex.I * Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I) := by
        simp only [← Complex.exp_add]
        congr 3
        push_cast
        ring
  have hi : Complex.I * (∫ θ in 0..2 * Real.pi,
      Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)) =
      (2 * (Real.pi : ℂ) * Complex.I) * (besselJZ n x : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    calc
      (∫ θ in 0..2 * Real.pi, Complex.I *
          Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)) =
          ∮ w in C(0, 1), Complex.exp ((x : ℂ) / 2 * (w - w⁻¹)) * w ^ (-n - 1) := by
        rw [circleIntegral]
        apply intervalIntegral.integral_congr
        intro θ hθ
        exact (hpoint θ).symm
      _ = _ := circleIntegral_besselCoefficient n x 1 one_pos
  apply mul_left_cancel₀ Complex.I_ne_zero
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hi


/-- First-derivative oscillatory estimate on an interval where `cos` is
bounded away from zero.  The explicit bound is not optimized; its purpose is
uniformity in the interval and integer order. -/
theorem norm_integral_exp_sin_sub_int_le (n : ℤ) {x a b m : ℝ}
    (hx : 0 < x) (hm : 0 < m) (hab : a ≤ b)
    (hcos : ∀ θ ∈ Set.uIcc a b, m ≤ |Real.cos θ|) :
    ‖∫ θ in a..b, Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)‖ ≤
      2 / (x * m) + ((|(n : ℝ)| + 1) / x) *
        (∫ θ in a..b, (Real.cos θ ^ 2)⁻¹) := by
  let A : ℝ → ℂ := fun θ => Complex.exp (((-n * θ : ℝ) : ℂ) * Complex.I)
  let G : ℝ → ℂ := fun θ => Complex.exp ((x * Real.sin θ : ℝ) * Complex.I)
  let u : ℝ → ℂ := fun θ => A θ / (Real.cos θ : ℂ)
  let v : ℝ → ℂ := fun θ => G θ / ((x : ℂ) * Complex.I)
  let u' : ℝ → ℂ := fun θ =>
    ((-(n : ℂ) * Complex.I * A θ) * (Real.cos θ : ℂ) +
      A θ * (Real.sin θ : ℂ)) / (Real.cos θ : ℂ) ^ 2
  let v' : ℝ → ℂ := fun θ => (Real.cos θ : ℂ) * G θ
  have hA (θ : ℝ) : HasDerivAt A (-(n : ℂ) * Complex.I * A θ) θ := by
    have hr : HasDerivAt (fun θ : ℝ => -n * θ) (-n : ℝ) θ := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id θ).const_mul (-n : ℝ)
    have hc := (hr.ofReal_comp.mul_const Complex.I).cexp
    rw [show -(n : ℂ) * Complex.I * A θ = A θ * (((-n : ℝ) : ℂ) * Complex.I) by
      dsimp only [A]
      push_cast
      ring]
    exact hc
  have hG (θ : ℝ) : HasDerivAt G (G θ * ((x * Real.cos θ : ℝ) : ℂ) * Complex.I) θ := by
    have hr : HasDerivAt (fun θ : ℝ => x * Real.sin θ) (x * Real.cos θ) θ := by
      exact (Real.hasDerivAt_sin θ).const_mul x
    have hc := (hr.ofReal_comp.mul_const Complex.I).cexp
    rw [show G θ * ((x * Real.cos θ : ℝ) : ℂ) * Complex.I =
      G θ * (((x * Real.cos θ : ℝ) : ℂ) * Complex.I) by ring]
    exact hc
  have hAn (θ : ℝ) : ‖A θ‖ = 1 := by
    exact Complex.norm_exp_ofReal_mul_I _
  have hGn (θ : ℝ) : ‖G θ‖ = 1 := by
    exact Complex.norm_exp_ofReal_mul_I _
  have hAc : Continuous A :=
    continuous_iff_continuousAt.mpr (fun θ => (hA θ).continuousAt)
  have hGc : Continuous G :=
    continuous_iff_continuousAt.mpr (fun θ => (hG θ).continuousAt)
  have hc : Continuous (fun θ : ℝ => (Real.cos θ : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_cos
  have hs : Continuous (fun θ : ℝ => (Real.sin θ : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_sin
  have hcos0 (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) : (Real.cos θ : ℂ) ≠ 0 := by
    have hmθ := hcos θ hθ
    have hcpos : 0 < |Real.cos θ| := lt_of_lt_of_le hm hmθ
    exact_mod_cast (abs_pos.mp hcpos)
  have hu (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) : HasDerivAt u (u' θ) θ := by
    have hd := (hA θ).div (Real.hasDerivAt_cos θ).ofReal_comp (hcos0 θ hθ)
    change HasDerivAt (fun θ => A θ / (Real.cos θ : ℂ)) (u' θ) θ
    rw [show u' θ = ((-(n : ℂ) * Complex.I * A θ) * (Real.cos θ : ℂ) -
      A θ * ((-Real.sin θ : ℝ) : ℂ)) / (Real.cos θ : ℂ) ^ 2 by
        dsimp only [u']
        push_cast
        ring]
    exact hd
  have hv (θ : ℝ) : HasDerivAt v (v' θ) θ := by
    have hd := (hG θ).div_const ((x : ℂ) * Complex.I)
    change HasDerivAt (fun θ => G θ / ((x : ℂ) * Complex.I)) (v' θ) θ
    rw [show v' θ = G θ * ((x * Real.cos θ : ℝ) : ℂ) * Complex.I /
      ((x : ℂ) * Complex.I) by
        dsimp only [v']
        field_simp [hx.ne', Complex.I_ne_zero]
        push_cast
        ring]
    exact hd
  have huv (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) :
      u θ * v' θ = Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I) := by
    dsimp only [u, v']
    rw [div_mul_eq_mul_div]
    have heq : A θ * ((Real.cos θ : ℂ) * G θ) / (Real.cos θ : ℂ) = A θ * G θ := by
      calc
        A θ * ((Real.cos θ : ℂ) * G θ) / (Real.cos θ : ℂ) =
            A θ * G θ * ((Real.cos θ : ℂ) / (Real.cos θ : ℂ)) := by ring
        _ = A θ * G θ := by rw [div_self (hcos0 θ hθ), mul_one]
    rw [heq]
    dsimp only [A, G]
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  have huprime_cont : ContinuousOn u' (Set.uIcc a b) := by
    apply ContinuousOn.div
    · exact (((continuous_const.mul hAc).mul hc).add (hAc.mul hs)).continuousOn
    · exact hc.pow 2 |>.continuousOn
    · intro θ hθ
      exact pow_ne_zero 2 (hcos0 θ hθ)
  have hvprime_cont : ContinuousOn v' (Set.uIcc a b) := (hc.mul hGc).continuousOn
  have hu_cont : ContinuousOn u (Set.uIcc a b) :=
    hAc.continuousOn.div hc.continuousOn (fun θ hθ => hcos0 θ hθ)
  have hv_cont : ContinuousOn v (Set.uIcc a b) :=
    hGc.continuousOn.div continuousOn_const (fun θ hθ =>
      mul_ne_zero (by exact_mod_cast hx.ne') Complex.I_ne_zero)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont
    (fun θ hθ => hu θ (by exact ⟨hθ.1.le, hθ.2.le⟩)) (fun θ hθ => hv θ)
    huprime_cont.intervalIntegrable hvprime_cont.intervalIntegrable
  have hboundary (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) :
      ‖u θ * v θ‖ ≤ 1 / (x * m) := by
    have hmθ : m ≤ ‖(Real.cos θ : ℂ)‖ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hcos θ hθ
    have hcpos : 0 < ‖(Real.cos θ : ℂ)‖ := lt_of_lt_of_le hm hmθ
    have hxm : 0 < x * m := mul_pos hx hm
    have hle : 1 / (x * ‖(Real.cos θ : ℂ)‖) ≤ 1 / (x * m) := by
      apply one_div_le_one_div_of_le hxm
      exact mul_le_mul_of_nonneg_left hmθ hx.le
    have heq : ‖u θ * v θ‖ = 1 / (x * ‖(Real.cos θ : ℂ)‖) := by
      simp only [u, v, norm_div, norm_mul, hAn, hGn, Complex.norm_real,
        Complex.norm_I, Real.norm_eq_abs, abs_of_pos hx, mul_one]
      ring
    rw [heq]
    exact hle
  have hremainder (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) :
      ‖u' θ * v θ‖ ≤ ((|(n : ℝ)| + 1) / x) * (Real.cos θ ^ 2)⁻¹ := by
    have hnum : ‖(-(n : ℂ) * Complex.I * A θ) * (Real.cos θ : ℂ) +
        A θ * (Real.sin θ : ℂ)‖ ≤ |(n : ℝ)| + 1 := by
      calc
        ‖(-(n : ℂ) * Complex.I * A θ) * (Real.cos θ : ℂ) +
            A θ * (Real.sin θ : ℂ)‖ ≤
            ‖(-(n : ℂ) * Complex.I * A θ) * (Real.cos θ : ℂ)‖ +
              ‖A θ * (Real.sin θ : ℂ)‖ := norm_add_le _ _
        _ = |(n : ℝ)| * |Real.cos θ| + |Real.sin θ| := by
          simp only [norm_mul, hAn, Complex.norm_I, Complex.norm_real,
            Complex.norm_intCast, norm_neg, Real.norm_eq_abs, mul_one, one_mul]
        _ ≤ |(n : ℝ)| + 1 := by
          apply add_le_add _ (Real.abs_sin_le_one θ)
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
    have hfrac : ‖(-(n : ℂ) * Complex.I * A θ) * (Real.cos θ : ℂ) +
        A θ * (Real.sin θ : ℂ)‖ / ‖(Real.cos θ : ℂ)‖ ^ 2 ≤
          (|(n : ℝ)| + 1) / ‖(Real.cos θ : ℂ)‖ ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg _)
    calc
      ‖u' θ * v θ‖ =
          (‖(-(n : ℂ) * Complex.I * A θ) * (Real.cos θ : ℂ) +
            A θ * (Real.sin θ : ℂ)‖ / ‖(Real.cos θ : ℂ)‖ ^ 2) * (1 / x) := by
        simp only [u', v, norm_div, norm_mul, hGn, norm_pow, Complex.norm_real,
          Complex.norm_I, Real.norm_eq_abs, abs_of_pos hx, mul_one]
      _ ≤ ((|(n : ℝ)| + 1) / ‖(Real.cos θ : ℂ)‖ ^ 2) * (1 / x) := by
        exact mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = ((|(n : ℝ)| + 1) / x) * (Real.cos θ ^ 2)⁻¹ := by
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        ring
  have hsec_cont : ContinuousOn (fun θ : ℝ => (Real.cos θ ^ 2)⁻¹) (Set.uIcc a b) := by
    apply ContinuousOn.inv₀ (Real.continuous_cos.pow 2).continuousOn
    intro θ hθ
    exact pow_ne_zero 2 (abs_pos.mp (lt_of_lt_of_le hm (hcos θ hθ)))
  have hR : ‖∫ θ in a..b, u' θ * v θ‖ ≤
      ((|(n : ℝ)| + 1) / x) * (∫ θ in a..b, (Real.cos θ ^ 2)⁻¹) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hab
      (f := fun θ => u' θ * v θ) (g := fun θ =>
        ((|(n : ℝ)| + 1) / x) * (Real.cos θ ^ 2)⁻¹)
      (by
        filter_upwards [] with θ hθ
        apply hremainder θ
        rw [Set.uIcc_of_le hab]
        exact ⟨hθ.1.le, hθ.2⟩)
      (hsec_cont.intervalIntegrable.const_mul _)
    rwa [intervalIntegral.integral_const_mul] at h
  have hE : (∫ θ in a..b, Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)) =
      u b * v b - u a * v a - ∫ θ in a..b, u' θ * v θ := by
    rw [← hibp]
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact (huv θ hθ).symm
  rw [hE]
  have htri := (norm_sub_le (u b * v b - u a * v a) (∫ θ in a..b, u' θ * v θ)).trans
    (add_le_add (norm_sub_le (u b * v b) (u a * v a)) le_rfl)
  have hb1 := hboundary b Set.right_mem_uIcc
  have hb2 := hboundary a Set.left_mem_uIcc
  have hmain := htri.trans (add_le_add (add_le_add hb1 hb2) hR)
  exact hmain.trans_eq (by ring)


/-- Fundamental-theorem evaluation of `∫ sec²`, away from the zeros of cosine. -/
lemma integral_inv_cos_sq (a b : ℝ)
    (hcos : ∀ θ ∈ Set.uIcc a b, Real.cos θ ≠ 0) :
    (∫ θ in a..b, (Real.cos θ ^ 2)⁻¹) = Real.tan b - Real.tan a := by
  have hcont : ContinuousOn (fun θ : ℝ => 1 / Real.cos θ ^ 2) (Set.uIcc a b) := by
    apply ContinuousOn.div continuousOn_const (Real.continuous_cos.pow 2).continuousOn
    intro θ hθ
    exact pow_ne_zero 2 (hcos θ hθ)
  simpa only [one_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Real.tan) (f' := fun θ => 1 / Real.cos θ ^ 2)
    (fun θ hθ => Real.hasDerivAt_tan (hcos θ hθ)) hcont.intervalIntegrable

lemma sin_le_abs_cos_of_first_quadrant {δ θ : ℝ}
    (hδ : 0 ≤ δ) (hδπ : δ ≤ Real.pi / 2) (hθ : 0 ≤ θ)
    (hθδ : θ ≤ Real.pi / 2 - δ) :
    Real.sin δ ≤ |Real.cos θ| := by
  have hc : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have hle := Real.cos_le_cos_of_nonneg_of_le_pi hθ
    (show Real.pi / 2 - δ ≤ Real.pi by linarith) hθδ
  rw [Real.cos_pi_div_two_sub] at hle
  simpa only [abs_of_nonneg hc] using hle

lemma cot_eq_inv_tan {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) :
    Real.cot δ = (Real.tan δ)⁻¹ := by
  have hs : Real.sin δ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hδ (by linarith))
  have hc : Real.cos δ ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, hδπ⟩)
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]
  field_simp [hs, hc]

lemma cot_le_inv_sin {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) :
    Real.cot δ ≤ (Real.sin δ)⁻¹ := by
  rw [Real.cot_eq_cos_div_sin, div_eq_mul_inv]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.cos_le_one δ)
    (inv_nonneg.mpr (Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)).le)


lemma norm_integral_exp_sin_sub_int_le_cot (n : ℤ) {x a b δ : ℝ}
    (hx : 0 < x) (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) (hab : a ≤ b)
    (hcos : ∀ θ ∈ Set.uIcc a b, Real.sin δ ≤ |Real.cos θ|)
    (htan : Real.tan b - Real.tan a = Real.cot δ) :
    ‖∫ θ in a..b, Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)‖ ≤
      2 / (x * Real.sin δ) + ((|(n : ℝ)| + 1) / x) * Real.cot δ := by
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  have hc0 : ∀ θ ∈ Set.uIcc a b, Real.cos θ ≠ 0 := by
    intro θ hθ
    exact abs_pos.mp (lt_of_lt_of_le hs (hcos θ hθ))
  have h := norm_integral_exp_sin_sub_int_le n hx hs hab hcos
  rwa [integral_inv_cos_sq a b hc0, htan] at h

lemma norm_integral_exp_sin_sub_int_le_length (n : ℤ) (x a b : ℝ) :
    ‖∫ θ in a..b, Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)‖ ≤
      |b - a| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ => Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I))
    (a := a) (b := b) (C := 1) (fun θ hθ => by
      rw [Complex.norm_exp_ofReal_mul_I])
  simpa using h


/-- Fixed-order Bessel decay with an explicit bandwidth parameter. -/
theorem norm_besselJZ_le_bandwidth (n : ℤ) {x δ : ℝ}
    (hx : 0 < x) (hδ : 0 < δ) (hδπ : δ < Real.pi / 2) :
    ‖besselJZ n x‖ ≤ (|(n : ℝ)| + 3) / (x * δ) + (2 / Real.pi) * δ := by
  let A : ℝ := Real.pi / 2 - δ
  let B : ℝ := Real.pi / 2 + δ
  let C : ℝ := 3 * Real.pi / 2 - δ
  let D : ℝ := 3 * Real.pi / 2 + δ
  have h0A : 0 ≤ A := by dsimp [A]; linarith
  have hAB : A ≤ B := by dsimp [A, B]; linarith
  have hBπ : B ≤ Real.pi := by dsimp [B]; linarith
  have hπC : Real.pi ≤ C := by dsimp [C]; linarith
  have hCD : C ≤ D := by dsimp [C, D]; linarith
  have hD2 : D ≤ 2 * Real.pi := by dsimp [D]; linarith
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  have hcos1 : ∀ θ ∈ Set.uIcc 0 A, Real.sin δ ≤ |Real.cos θ| := by
    intro θ hθ
    rw [Set.uIcc_of_le h0A] at hθ
    exact sin_le_abs_cos_of_first_quadrant hδ.le hδπ.le hθ.1 (by simpa [A] using hθ.2)
  have hcos2 : ∀ θ ∈ Set.uIcc B Real.pi, Real.sin δ ≤ |Real.cos θ| := by
    intro θ hθ
    rw [Set.uIcc_of_le hBπ] at hθ
    dsimp [B] at hθ
    have h := sin_le_abs_cos_of_first_quadrant hδ.le hδπ.le
      (θ := Real.pi - θ) (by linarith [hθ.2]) (by linarith [hθ.1])
    have hc : Real.cos θ = -Real.cos (Real.pi - θ) := by
      calc
        Real.cos θ = Real.cos (Real.pi - (Real.pi - θ)) := by congr 1; ring
        _ = -Real.cos (Real.pi - θ) := Real.cos_pi_sub _
    rw [hc, abs_neg]
    exact h
  have hcos3 : ∀ θ ∈ Set.uIcc Real.pi C, Real.sin δ ≤ |Real.cos θ| := by
    intro θ hθ
    rw [Set.uIcc_of_le hπC] at hθ
    dsimp [C] at hθ
    have h := sin_le_abs_cos_of_first_quadrant hδ.le hδπ.le
      (θ := θ - Real.pi) (by linarith [hθ.1]) (by linarith [hθ.2])
    have hc : Real.cos θ = -Real.cos (θ - Real.pi) := by
      calc
        Real.cos θ = Real.cos ((θ - Real.pi) + Real.pi) := by congr 1; ring
        _ = -Real.cos (θ - Real.pi) := Real.cos_add_pi _
    rw [hc, abs_neg]
    exact h
  have hcos4 : ∀ θ ∈ Set.uIcc D (2 * Real.pi), Real.sin δ ≤ |Real.cos θ| := by
    intro θ hθ
    rw [Set.uIcc_of_le hD2] at hθ
    dsimp [D] at hθ
    have h := sin_le_abs_cos_of_first_quadrant hδ.le hδπ.le
      (θ := 2 * Real.pi - θ) (by linarith [hθ.2])
      (by linarith [hθ.1])
    simpa only [Real.cos_two_pi_sub] using h
  have htan1 : Real.tan A - Real.tan 0 = Real.cot δ := by
    dsimp [A]
    rw [Real.tan_pi_div_two_sub, Real.tan_zero, sub_zero, cot_eq_inv_tan hδ hδπ]
  have htan2 : Real.tan Real.pi - Real.tan B = Real.cot δ := by
    have hBt : Real.tan B = -Real.cot δ := by
      dsimp [B]
      rw [show Real.pi / 2 + δ = Real.pi / 2 - (-δ) by ring,
        Real.tan_pi_div_two_sub, Real.tan_neg, inv_neg, cot_eq_inv_tan hδ hδπ]
    rw [hBt, Real.tan_pi]
    ring
  have htan3 : Real.tan C - Real.tan Real.pi = Real.cot δ := by
    have hCt : Real.tan C = Real.cot δ := by
      dsimp [C]
      rw [show 3 * Real.pi / 2 - δ = (Real.pi / 2 - δ) + Real.pi by ring,
        Real.tan_add_pi, Real.tan_pi_div_two_sub, cot_eq_inv_tan hδ hδπ]
    rw [hCt, Real.tan_pi, sub_zero]
  have htan4 : Real.tan (2 * Real.pi) - Real.tan D = Real.cot δ := by
    have hDt : Real.tan D = -Real.cot δ := by
      dsimp [D]
      rw [show 3 * Real.pi / 2 + δ = (Real.pi / 2 - (-δ)) + Real.pi by ring,
        Real.tan_add_pi, Real.tan_pi_div_two_sub, Real.tan_neg, inv_neg,
        cot_eq_inv_tan hδ hδπ]
    have ht2 : Real.tan (2 * Real.pi) = 0 := by
      rw [two_mul, Real.tan_add_pi, Real.tan_pi]
    rw [hDt, ht2]
    ring
  have hO1 := norm_integral_exp_sin_sub_int_le_cot n hx hδ hδπ h0A hcos1 htan1
  have hO2 := norm_integral_exp_sin_sub_int_le_cot n hx hδ hδπ hBπ hcos2 htan2
  have hO3 := norm_integral_exp_sin_sub_int_le_cot n hx hδ hδπ hπC hcos3 htan3
  have hO4 := norm_integral_exp_sin_sub_int_le_cot n hx hδ hδπ hD2 hcos4 htan4
  have hout : 2 / (x * Real.sin δ) + ((|(n : ℝ)| + 1) / x) * Real.cot δ ≤
      (|(n : ℝ)| + 3) / (x * Real.sin δ) := by
    have hc := cot_le_inv_sin hδ hδπ
    have hK : 0 ≤ (|(n : ℝ)| + 1) / x := by positivity
    calc
      2 / (x * Real.sin δ) + ((|(n : ℝ)| + 1) / x) * Real.cot δ ≤
          2 / (x * Real.sin δ) + ((|(n : ℝ)| + 1) / x) * (Real.sin δ)⁻¹ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hc hK)
      _ = (|(n : ℝ)| + 3) / (x * Real.sin δ) := by
        field_simp [hx.ne', hs.ne']
        ring
  have hO1' := hO1.trans hout
  have hO2' := hO2.trans hout
  have hO3' := hO3.trans hout
  have hO4' := hO4.trans hout
  have hW1 : ‖∫ θ in A..B,
      Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)‖ ≤ 2 * δ := by
    have h := norm_integral_exp_sin_sub_int_le_length n x A B
    apply h.trans_eq
    dsimp [A, B]
    rw [show Real.pi / 2 + δ - (Real.pi / 2 - δ) = 2 * δ by ring,
      abs_of_pos (by positivity)]
  have hW2 : ‖∫ θ in C..D,
      Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)‖ ≤ 2 * δ := by
    have h := norm_integral_exp_sin_sub_int_le_length n x C D
    apply h.trans_eq
    dsimp [C, D]
    rw [show 3 * Real.pi / 2 + δ - (3 * Real.pi / 2 - δ) = 2 * δ by ring,
      abs_of_pos (by positivity)]
  let F : ℝ → ℂ := fun θ =>
    Complex.exp (((x * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  let p : ℕ → ℝ := fun k => match k with
    | 0 => 0 | 1 => A | 2 => B | 3 => Real.pi | 4 => C | 5 => D | _ => 2 * Real.pi
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := F) (a := p) (n := 6) (fun k hk => hF.intervalIntegrable _ _)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, p] at hsplit
  have htri := norm_sum_le (Finset.range 6)
    (fun k => ∫ θ in p k..p (k + 1), F θ)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, p] at htri
  have hsum := htri.trans (show
      ‖∫ θ in 0..A, F θ‖ + ‖∫ θ in A..B, F θ‖ + ‖∫ θ in B..Real.pi, F θ‖ +
          ‖∫ θ in Real.pi..C, F θ‖ + ‖∫ θ in C..D, F θ‖ + ‖∫ θ in D..2 * Real.pi, F θ‖ ≤
        4 * ((|(n : ℝ)| + 3) / (x * Real.sin δ)) + 4 * δ by
      dsimp only [F] at *
      nlinarith [hO1', hO2', hO3', hO4', hW1, hW2])
  have hrecip : 1 / (x * Real.sin δ) ≤ Real.pi / (2 * x * δ) := by
    have hj := Real.mul_le_sin hδ.le hδπ.le
    have hm := mul_le_mul_of_nonneg_left hj hx.le
    have hp : 0 < x * (2 / Real.pi * δ) := by positivity
    have hr := one_div_le_one_div_of_le hp hm
    apply hr.trans_eq
    field_simp [hx.ne', hδ.ne', Real.pi_ne_zero]
  have hscale : 4 * ((|(n : ℝ)| + 3) / (x * Real.sin δ)) + 4 * δ ≤
      (2 * Real.pi) * ((|(n : ℝ)| + 3) / (x * δ) + (2 / Real.pi) * δ) := by
    calc
      4 * ((|(n : ℝ)| + 3) / (x * Real.sin δ)) + 4 * δ =
          4 * (|(n : ℝ)| + 3) * (1 / (x * Real.sin δ)) + 4 * δ := by ring
      _ ≤ 4 * (|(n : ℝ)| + 3) * (Real.pi / (2 * x * δ)) + 4 * δ := by
        exact add_le_add (mul_le_mul_of_nonneg_left hrecip
          (show 0 ≤ 4 * (|(n : ℝ)| + 3) by positivity)) le_rfl
      _ = (2 * Real.pi) * ((|(n : ℝ)| + 3) / (x * δ) + (2 / Real.pi) * δ) := by
        field_simp [Real.pi_ne_zero, hx.ne', hδ.ne']
        ring
  have hint : ‖∫ θ in 0..2 * Real.pi, F θ‖ ≤
      (2 * Real.pi) * ((|(n : ℝ)| + 3) / (x * δ) + (2 / Real.pi) * δ) := by
    rw [← hsplit]
    exact hsum.trans hscale
  have hrep := besselJZ_eq_two_pi_integral n x
  change (∫ θ in 0..2 * Real.pi, F θ) = _ at hrep
  have hnormrep : ‖∫ θ in 0..2 * Real.pi, F θ‖ =
      2 * Real.pi * ‖besselJZ n x‖ := by
    rw [hrep]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hnormrep] at hint
  exact le_of_mul_le_mul_left hint (by positivity : 0 < 2 * Real.pi)


/-- Explicit fixed-order large-argument Bessel decay.  In particular, for
each fixed integer order `n`, `J_n(x) = O(x⁻¹/²)` as `x → ∞`. -/
theorem norm_besselJZ_le_order_add_four_div_sqrt (n : ℤ) {x : ℝ} (hx : 1 ≤ x) :
    ‖besselJZ n x‖ ≤ (|(n : ℝ)| + 4) / Real.sqrt x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  let δ : ℝ := 1 / Real.sqrt x
  have hδ : 0 < δ := one_div_pos.mpr hs
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    exact (div_le_one hs).2 hs1
  have hδπ : δ < Real.pi / 2 := by
    apply lt_of_le_of_lt hδ1
    linarith [Real.pi_gt_three]
  have h := norm_besselJZ_le_bandwidth n hx0 hδ hδπ
  have hxd : x * δ = Real.sqrt x := by
    dsimp [δ]
    field_simp [hs.ne']
    exact (Real.sq_sqrt hx0.le).symm
  rw [hxd] at h
  have hpi : 2 / Real.pi ≤ 1 := by
    apply (div_le_one Real.pi_pos).2
    linarith [Real.pi_gt_three]
  have hsecond : (2 / Real.pi) * δ ≤ 1 / Real.sqrt x := by
    dsimp [δ]
    simpa using mul_le_mul_of_nonneg_right hpi
      (one_div_nonneg.mpr hs.le)
  apply h.trans
  calc
    (|(n : ℝ)| + 3) / Real.sqrt x + (2 / Real.pi) * δ ≤
        (|(n : ℝ)| + 3) / Real.sqrt x + 1 / Real.sqrt x :=
      add_le_add le_rfl hsecond
    _ = (|(n : ℝ)| + 4) / Real.sqrt x := by ring


/-- Uniform version on the nonnegative line, with the harmless factor two
used to join the small- and large-argument regimes. -/
theorem norm_besselJZ_le_two_mul_order_add_four_div_sqrt_one_add
    (n : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    ‖besselJZ n x‖ ≤
      (2 * (|(n : ℝ)| + 4)) / Real.sqrt (1 + x) := by
  by_cases hx1 : 1 ≤ x
  · have h := norm_besselJZ_le_order_add_four_div_sqrt n hx1
    have hs : 0 < Real.sqrt (1 + x) := by positivity
    have hsx : 0 < Real.sqrt x := by positivity
    have hsqrt : Real.sqrt (1 + x) ≤ 2 * Real.sqrt x := by
      calc
        Real.sqrt (1 + x) ≤ Real.sqrt (4 * x) := by
          apply Real.sqrt_le_sqrt
          linarith
        _ = 2 * Real.sqrt x := by
          rw [show 4 * x = 2 ^ 2 * x by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    apply h.trans
    calc
      (|(n : ℝ)| + 4) / Real.sqrt x =
          (2 * (|(n : ℝ)| + 4)) / (2 * Real.sqrt x) := by ring
      _ ≤ (2 * (|(n : ℝ)| + 4)) / Real.sqrt (1 + x) :=
        div_le_div_of_nonneg_left (by positivity) hs hsqrt
  · have hxlt : x < 1 := lt_of_not_ge hx1
    have hs : 0 < Real.sqrt (1 + x) := by positivity
    have hsqrt : Real.sqrt (1 + x) ≤ 2 := by
      calc
        Real.sqrt (1 + x) ≤ Real.sqrt 4 := by
          apply Real.sqrt_le_sqrt
          linarith
        _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    apply (norm_besselJZ_le_one n x).trans
    apply (le_div_iff₀ hs).2
    have hC : 0 ≤ |(n : ℝ)| := abs_nonneg _
    nlinarith

theorem norm_besselJ_zero_le_eight_div_sqrt_one_add {x : ℝ} (hx : 0 ≤ x) :
    ‖besselJ 0 x‖ ≤ 8 / Real.sqrt (1 + x) := by
  change ‖besselJZ (0 : ℤ) x‖ ≤ _
  have h := norm_besselJZ_le_two_mul_order_add_four_div_sqrt_one_add (0 : ℤ) hx
  norm_num at h ⊢
  exact h

theorem norm_besselJ_one_le_ten_div_sqrt_one_add {x : ℝ} (hx : 0 ≤ x) :
    ‖besselJ 1 x‖ ≤ 10 / Real.sqrt (1 + x) := by
  change ‖besselJZ (1 : ℤ) x‖ ≤ _
  have h := norm_besselJZ_le_two_mul_order_add_four_div_sqrt_one_add (1 : ℤ) hx
  norm_num at h ⊢
  exact h


/-- Fixed-order Bessel functions are `O(x⁻¹/²)` at infinity, expressed with
`1 / sqrt x` so no real-power normalization is needed by downstream proofs. -/
theorem isBigO_besselJZ_inv_sqrt (n : ℤ) :
    (fun x : ℝ => besselJZ n x) =O[atTop] (fun x : ℝ => 1 / Real.sqrt x) := by
  apply Asymptotics.IsBigO.of_bound (|(n : ℝ)| + 4)
  filter_upwards [eventually_ge_atTop 1] with x hx
  have h := norm_besselJZ_le_order_add_four_div_sqrt n hx
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (one_div_nonneg.mpr hs)]
  simpa only [mul_one_div] using h


/-- The cosine-weighted Jacobi--Anger integral vanishes over a full period. -/
lemma integral_cos_mul_exp_sin (x : ℝ) :
    (∫ θ in 0..2 * Real.pi,
      (Real.cos θ : ℂ) * Complex.exp ((x * Real.sin θ : ℝ) * Complex.I)) = 0 := by
  by_cases hx : x = 0
  · subst x
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    rw [intervalIntegral.integral_ofReal, integral_cos]
    simp [Real.sin_two_pi]
  · let G : ℝ → ℂ := fun θ =>
      Complex.exp ((x * Real.sin θ : ℝ) * Complex.I) / ((x : ℂ) * Complex.I)
    have hderiv (θ : ℝ) : HasDerivAt G
        ((Real.cos θ : ℂ) * Complex.exp ((x * Real.sin θ : ℝ) * Complex.I)) θ := by
      have hr : HasDerivAt (fun θ : ℝ => x * Real.sin θ) (x * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).const_mul x
      have hd := (hr.ofReal_comp.mul_const Complex.I).cexp.div_const ((x : ℂ) * Complex.I)
      change HasDerivAt G _ θ
      rw [show (Real.cos θ : ℂ) * Complex.exp ((x * Real.sin θ : ℝ) * Complex.I) =
        Complex.exp ((x * Real.sin θ : ℝ) * Complex.I) *
          (((x * Real.cos θ : ℝ) : ℂ) * Complex.I) / ((x : ℂ) * Complex.I) by
        field_simp [hx, Complex.I_ne_zero]
        push_cast
        ring]
      exact hd
    have hc : Continuous (fun θ : ℝ =>
        (Real.cos θ : ℂ) * Complex.exp ((x * Real.sin θ : ℝ) * Complex.I)) := by
      fun_prop
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
      (f := G) (f' := fun θ =>
        (Real.cos θ : ℂ) * Complex.exp ((x * Real.sin θ : ℝ) * Complex.I))
      (fun θ hθ => hderiv θ) (hc.intervalIntegrable (μ := volume) _ _)
    simpa [G, Real.sin_two_pi, Real.sin_zero] using hi


/-- Dominated differentiation of the full-period Jacobi--Anger integral. -/
lemma hasDerivAt_integral_exp_sin (x : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ θ in 0..2 * Real.pi,
      Complex.exp ((x * Real.sin θ : ℝ) * Complex.I))
      (∫ θ in 0..2 * Real.pi, (Real.sin θ : ℂ) * Complex.I *
        Complex.exp ((x * Real.sin θ : ℝ) * Complex.I)) x := by
  let F : ℝ → ℝ → ℂ := fun x θ => Complex.exp ((x * Real.sin θ : ℝ) * Complex.I)
  let F' : ℝ → ℝ → ℂ := fun x θ => (Real.sin θ : ℂ) * Complex.I * F x θ
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := 0) (b := 2 * Real.pi) (x₀ := x) (F := F) (F' := F')
    (bound := fun _ => 1) (s := Set.univ) (μ := volume) Filter.univ_mem
    (by
      filter_upwards [] with y
      exact (by fun_prop : Continuous (F y)).aestronglyMeasurable)
    ((by fun_prop : Continuous (F x)).intervalIntegrable _ _)
    (by fun_prop : Continuous (F' x)).aestronglyMeasurable
    (by
      filter_upwards [] with θ hθ y hy
      dsimp only [F', F]
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, mul_one]
      exact Real.abs_sin_le_one θ)
    (intervalIntegrable_const)
    (by
      filter_upwards [] with θ hθ y hy
      have hr : HasDerivAt (fun y : ℝ => y * Real.sin θ) (Real.sin θ) y := by
        simpa only [id_eq, one_mul] using (hasDerivAt_id y).mul_const (Real.sin θ)
      have hc := (hr.ofReal_comp.mul_const Complex.I).cexp
      rw [show F' y θ = F y θ * ((Real.sin θ : ℂ) * Complex.I) by
        dsimp only [F', F]
        ring]
      exact hc)
  exact h.2

/-- The derivative integrand integrates to `-2π J_1(x)`. -/
lemma integral_sin_I_exp_sin_eq_neg_two_pi_besselJ_one (x : ℝ) :
    (∫ θ in 0..2 * Real.pi, (Real.sin θ : ℂ) * Complex.I *
      Complex.exp ((x * Real.sin θ : ℝ) * Complex.I)) =
        -(2 * (Real.pi : ℂ)) * (besselJ 1 x : ℂ) := by
  let C : ℝ → ℂ := fun θ => (Real.cos θ : ℂ) *
    Complex.exp ((x * Real.sin θ : ℝ) * Complex.I)
  let D : ℝ → ℂ := fun θ => (Real.sin θ : ℂ) * Complex.I *
    Complex.exp ((x * Real.sin θ : ℝ) * Complex.I)
  have hpoint (θ : ℝ) :
      Complex.exp (((x * Real.sin θ - (1 : ℤ) * θ : ℝ) : ℂ) * Complex.I) =
        C θ - D θ := by
    rw [show Complex.exp (((x * Real.sin θ - (1 : ℤ) * θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x * Real.sin θ : ℝ) * Complex.I) *
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) by
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring]
    rw [show Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
      (Real.cos (-θ) : ℂ) + (Real.sin (-θ) : ℂ) * Complex.I by
      exact Complex.exp_ofReal_mul_I (-θ)]
    rw [Real.cos_neg, Real.sin_neg]
    dsimp only [C, D]
    push_cast
    ring
  have hC : Continuous C := by dsimp [C]; fun_prop
  have hD : Continuous D := by dsimp [D]; fun_prop
  have hJ : (∫ θ in 0..2 * Real.pi,
      Complex.exp (((x * Real.sin θ - (1 : ℤ) * θ : ℝ) : ℂ) * Complex.I)) =
        -(∫ θ in 0..2 * Real.pi, D θ) := by
    calc
      (∫ θ in 0..2 * Real.pi,
          Complex.exp (((x * Real.sin θ - (1 : ℤ) * θ : ℝ) : ℂ) * Complex.I)) =
          ∫ θ in 0..2 * Real.pi, (C θ - D θ) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        exact hpoint θ
      _ = (∫ θ in 0..2 * Real.pi, C θ) - ∫ θ in 0..2 * Real.pi, D θ :=
        intervalIntegral.integral_sub (hC.intervalIntegrable _ _) (hD.intervalIntegrable _ _)
      _ = -(∫ θ in 0..2 * Real.pi, D θ) := by
        rw [show (∫ θ in 0..2 * Real.pi, C θ) = 0 from integral_cos_mul_exp_sin x]
        ring
  have hrep := besselJZ_eq_two_pi_integral (1 : ℤ) x
  change (∫ θ in 0..2 * Real.pi, D θ) = _
  rw [hrep] at hJ
  change (∫ θ in 0..2 * Real.pi, D θ) =
    -(2 * (Real.pi : ℂ)) * (besselJZ (1 : ℤ) x : ℂ)
  linear_combination hJ


/-- The classical derivative identity `J₀' = -J₁` for the actual Bessel
power series. -/
theorem hasDerivAt_besselJ_zero (x : ℝ) :
    HasDerivAt (besselJ 0) (-besselJ 1 x) x := by
  have hI := hasDerivAt_integral_exp_sin x
  rw [integral_sin_I_exp_sin_eq_neg_two_pi_besselJ_one] at hI
  have hscaled : HasDerivAt (fun y : ℝ => (2 * (Real.pi : ℂ)) * (besselJ 0 y : ℂ))
      (-(2 * (Real.pi : ℂ)) * (besselJ 1 x : ℂ)) x := by
    apply hI.congr_of_eventuallyEq
    filter_upwards [] with y
    change (2 * (Real.pi : ℂ)) * (besselJZ (0 : ℤ) y : ℂ) = _
    simpa using (besselJZ_eq_two_pi_integral (0 : ℤ) y).symm
  have hJ := hscaled.div_const (2 * (Real.pi : ℂ))
  have hfun : (fun y : ℝ => ((2 * (Real.pi : ℂ)) * (besselJ 0 y : ℂ)) /
      (2 * (Real.pi : ℂ))) = (fun y : ℝ => (besselJ 0 y : ℂ)) := by
    funext y
    field_simp [Real.pi_ne_zero]
  rw [hfun] at hJ
  have hder : (-(2 * (Real.pi : ℂ)) * (besselJ 1 x : ℂ)) /
      (2 * (Real.pi : ℂ)) = -(besselJ 1 x : ℂ) := by
    field_simp [Real.pi_ne_zero]
  rw [hder] at hJ
  have hr := (Complex.reCLM.hasFDerivAt).comp x hJ.hasFDerivAt
  have hr' := hr.hasDerivAt
  simpa [Function.comp_def] using hr'


/-- Mean-value estimate for `J₀`, with an explicit integrable square-root
factor. -/
theorem norm_besselJ_zero_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖besselJ 0 b - besselJ 0 a‖ ≤
      (10 / Real.sqrt (1 + a)) * (b - a) := by
  have hdiff : ∀ ξ ∈ Set.Icc a b, DifferentiableAt ℝ (besselJ 0) ξ := by
    intro ξ hξ
    exact (hasDerivAt_besselJ_zero ξ).differentiableAt
  have hbound : ∀ ξ ∈ Set.Icc a b,
      ‖deriv (besselJ 0) ξ‖ ≤ 10 / Real.sqrt (1 + a) := by
    intro ξ hξ
    have hξ0 : 0 ≤ ξ := ha.trans hξ.1
    rw [(hasDerivAt_besselJ_zero ξ).deriv, norm_neg]
    apply (norm_besselJ_one_le_ten_div_sqrt_one_add hξ0).trans
    apply div_le_div_of_nonneg_left (by norm_num)
      (Real.sqrt_pos.mpr (by linarith))
    exact Real.sqrt_le_sqrt (by linarith [hξ.1])
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_Icc a b)
    (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Set.Icc a b from ⟨hab, le_rfl⟩)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hab)] at h
  exact h


/-- Squared mean-value estimate for the Bessel characteristic function. -/
theorem norm_besselJ_zero_sq_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖besselJ 0 b ^ 2 - besselJ 0 a ^ 2‖ ≤
      (20 / Real.sqrt (1 + a)) * (b - a) := by
  have hdiff := norm_besselJ_zero_sub_le ha hab
  have h0a : ‖besselJ 0 a‖ ≤ 1 := by
    change ‖besselJZ (0 : ℤ) a‖ ≤ 1
    exact norm_besselJZ_le_one 0 a
  have h0b : ‖besselJ 0 b‖ ≤ 1 := by
    change ‖besselJZ (0 : ℤ) b‖ ≤ 1
    exact norm_besselJZ_le_one 0 b
  have hfactor : ‖besselJ 0 b + besselJ 0 a‖ ≤ 2 :=
    (norm_add_le _ _).trans (by nlinarith [h0b, h0a])
  have hnorm : ‖besselJ 0 b ^ 2 - besselJ 0 a ^ 2‖ ≤
      ‖besselJ 0 b - besselJ 0 a‖ * 2 := by
    rw [show besselJ 0 b ^ 2 - besselJ 0 a ^ 2 =
      (besselJ 0 b - besselJ 0 a) * (besselJ 0 b + besselJ 0 a) by ring,
      norm_mul]
    exact mul_le_mul_of_nonneg_left hfactor (norm_nonneg _)
  apply hnorm.trans
  calc
    ‖besselJ 0 b - besselJ 0 a‖ * 2 ≤
        ((10 / Real.sqrt (1 + a)) * (b - a)) * 2 :=
      mul_le_mul_of_nonneg_right hdiff (by norm_num)
    _ = (20 / Real.sqrt (1 + a)) * (b - a) := by ring

end LargestTypicalDegrees
