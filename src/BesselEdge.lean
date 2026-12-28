/-
Uniform near-edge estimates for integer-order Bessel functions.

The general concave-phase bounds in `BesselVanDerCorput` are applied to
`2*t*sin θ - n*θ`.  Unlike the fixed-order estimate, the constants do not
grow with `n`.
-/
import BesselVanDerCorput

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Oscillatory estimate on `[0, π]`, with an arbitrary central bandwidth.
Only the lower bound `t ≤ n` is needed; this is what makes the estimate
uniform throughout the near-edge regime. -/
theorem norm_integral_besselPhase_zero_pi_le
    (n δ t : ℝ) (ht : 0 < t) (hn : t ≤ n) (hδ : 0 < δ) (hδπ : δ ≤ Real.pi / 2) :
    ‖∫ θ in 0..Real.pi,
      Complex.exp (((2 * t * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)‖ ≤
      δ + 8 / Real.sqrt ((4 / Real.pi) * t * δ) + 4 / t := by
  let f : ℝ → ℝ := fun θ => 2 * t * Real.sin θ - n * θ
  let fp : ℝ → ℝ := fun θ => 2 * t * Real.cos θ - n
  let fpp : ℝ → ℝ := fun θ => -(2 * t) * Real.sin θ
  have hf (θ : ℝ) : HasDerivAt f (fp θ) θ := by
    have h := ((Real.hasDerivAt_sin θ).const_mul (2 * t)).sub
      ((hasDerivAt_id θ).const_mul n)
    convert! h using 1
    dsimp [fp]
    ring
  have hfp (θ : ℝ) : HasDerivAt fp (fpp θ) θ := by
    have h := ((Real.hasDerivAt_cos θ).const_mul (2 * t)).sub_const n
    convert! h using 1
    dsimp [fpp]
    ring
  have hfppcont : Continuous fpp := by
    dsimp [fpp]
    fun_prop
  have hsmall : ‖∫ θ in 0..δ, Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤ δ := by
    apply (norm_integral_cexp_le_length f 0 δ).trans_eq
    rw [sub_zero, abs_of_pos hδ]
  have hM : 0 < (4 / Real.pi) * t * δ := by positivity
  have hmiddle : ‖∫ θ in δ..Real.pi / 2, Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      8 / Real.sqrt ((4 / Real.pi) * t * δ) := by
    apply norm_integral_cexp_le_eight_div_sqrt f fp fpp hδπ hM
    · intro θ hθ
      exact hf θ
    · intro θ hθ
      exact hfp θ
    · exact hfppcont.continuousOn
    · intro θ hθ
      rw [Set.uIcc_of_le hδπ] at hθ
      have hθ0 : 0 ≤ θ := hδ.le.trans hθ.1
      have hs := Real.mul_le_sin hθ0 hθ.2
      have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * t by positivity)
      dsimp [fpp]
      calc
        (4 / Real.pi) * t * δ = 2 * t * (2 / Real.pi * δ) := by ring
        _ ≤ 2 * t * (2 / Real.pi * θ) := by
          gcongr
          exact hθ.1
        _ ≤ 2 * t * Real.sin θ := hmul
        _ = -(-(2 * t) * Real.sin θ) := by ring
  have houter : ‖∫ θ in Real.pi / 2..Real.pi,
      Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤ 4 / t := by
    apply norm_integral_cexp_le_of_concave f fp fpp
      (show Real.pi / 2 ≤ Real.pi by linarith [Real.pi_pos]) ht
    · intro θ hθ
      exact hf θ
    · intro θ hθ
      exact hfp θ
    · exact hfppcont.continuousOn
    · intro θ hθ
      rw [Set.uIcc_of_le (show Real.pi / 2 ≤ Real.pi by linarith [Real.pi_pos])] at hθ
      have hθpi : θ ≤ Real.pi := hθ.2
      have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1
        (by linarith [Real.pi_pos] : θ ≤ Real.pi + Real.pi / 2)
      have hnonpos : fp θ ≤ 0 := by
        dsimp [fp]
        nlinarith
      rw [abs_of_nonpos hnonpos]
      dsimp [fp]
      nlinarith
    · intro θ hθ
      rw [Set.uIcc_of_le (show Real.pi / 2 ≤ Real.pi by linarith [Real.pi_pos])] at hθ
      have hθpi : θ ≤ Real.pi := hθ.2
      have hθ0 : 0 ≤ θ := by linarith [hθ.1, Real.pi_pos]
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
      dsimp [fpp]
      nlinarith
  let F : ℝ → ℂ := fun θ => Complex.exp ((f θ : ℂ) * Complex.I)
  have hF : Continuous F := by
    dsimp [F, f]
    fun_prop
  have hInt (a b : ℝ) : IntervalIntegrable F volume a b := hF.intervalIntegrable _ _
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hInt 0 δ) (hInt δ (Real.pi / 2))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hInt 0 (Real.pi / 2)) (hInt (Real.pi / 2) Real.pi)
  change ‖∫ θ in 0..Real.pi, F θ‖ ≤ _
  rw [← hs2, ← hs1]
  calc
    ‖(∫ θ in 0..δ, F θ) + (∫ θ in δ..Real.pi / 2, F θ) +
        ∫ θ in Real.pi / 2..Real.pi, F θ‖ ≤
      ‖∫ θ in 0..δ, F θ‖ + ‖∫ θ in δ..Real.pi / 2, F θ‖ +
        ‖∫ θ in Real.pi / 2..Real.pi, F θ‖ := by
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ δ + 8 / Real.sqrt ((4 / Real.pi) * t * δ) + 4 / t :=
      add_le_add (add_le_add hsmall hmiddle) houter

/-- The second half of the Jacobi--Anger period is the complex conjugate of
its first half. -/
lemma norm_besselPhase_full_le_two_zero_pi (n : ℤ) (t : ℝ) :
    ‖∫ θ in 0..2 * Real.pi,
      Complex.exp (((2 * t * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ ≤
    2 * ‖∫ θ in 0..Real.pi,
      Complex.exp (((2 * t * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ := by
  let F : ℝ → ℂ := fun θ =>
    Complex.exp (((2 * t * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)
  have hpoint (θ : ℝ) : F (2 * Real.pi - θ) = (starRingEnd ℂ) (F θ) := by
    let z : ℂ := (((2 * t * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)
    have harg : (((2 * t * Real.sin (2 * Real.pi - θ) - (n : ℝ) * (2 * Real.pi - θ) : ℝ) : ℂ) *
        Complex.I) = -z - (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [Real.sin_two_pi_sub]
      dsimp [z]
      push_cast
      ring
    change Complex.exp (((2 * t * Real.sin (2 * Real.pi - θ) -
      (n : ℝ) * (2 * Real.pi - θ) : ℝ) : ℂ) * Complex.I) = _
    rw [harg, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    have hz : -z = (starRingEnd ℂ) z := by
      dsimp [z]
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hz, Complex.exp_conj]
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  have hcomp := intervalIntegral.integral_comp_sub_left F (2 * Real.pi) (a := 0) (b := Real.pi)
  have hsub : (∫ θ in Real.pi..2 * Real.pi, F θ) =
      ∫ θ in 0..Real.pi, (starRingEnd ℂ) (F θ) := by
    calc
      (∫ θ in Real.pi..2 * Real.pi, F θ) = ∫ θ in 0..Real.pi, F (2 * Real.pi - θ) := by
        simpa only [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] using hcomp.symm
      _ = ∫ θ in 0..Real.pi, (starRingEnd ℂ) (F θ) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        exact hpoint θ
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) 0 Real.pi) (hF.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  change ‖∫ θ in 0..2 * Real.pi, F θ‖ ≤ _
  rw [← hsplit, hsub, intervalIntegral.intervalIntegral_conj]
  calc
    ‖(∫ θ in 0..Real.pi, F θ) + (starRingEnd ℂ) (∫ θ in 0..Real.pi, F θ)‖ ≤
        ‖∫ θ in 0..Real.pi, F θ‖ + ‖(starRingEnd ℂ) (∫ θ in 0..Real.pi, F θ)‖ :=
      norm_add_le _ _
    _ = 2 * ‖∫ θ in 0..Real.pi, F θ‖ := by simp; ring

/-- Half-period control of an actual integer-order Bessel function. -/
lemma norm_besselJZ_two_mul_le_zero_pi (n : ℤ) {t B : ℝ}
    (hB : ‖∫ θ in 0..Real.pi,
      Complex.exp (((2 * t * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ ≤ B) :
    ‖besselJZ n (2 * t)‖ ≤ B / Real.pi := by
  have hrep := besselJZ_eq_two_pi_integral n (2 * t)
  have hfull := norm_besselPhase_full_le_two_zero_pi n t
  change (∫ θ in 0..2 * Real.pi,
    Complex.exp (((2 * t * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)) = _ at hrep
  have hnorm : ‖∫ θ in 0..2 * Real.pi,
      Complex.exp (((2 * t * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ =
      2 * Real.pi * ‖besselJZ n (2 * t)‖ := by
    rw [hrep]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hnorm] at hfull
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hpi : 0 < 2 * Real.pi := by positivity
  apply le_of_mul_le_mul_left (a := 2 * Real.pi) ?_ hpi
  calc
    2 * Real.pi * ‖besselJZ n (2 * t)‖ ≤
        2 * ‖∫ θ in 0..Real.pi,
          Complex.exp (((2 * t * Real.sin θ - (n : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ := hfull
    _ ≤ 2 * B := by gcongr
    _ = 2 * Real.pi * (B / Real.pi) := by field_simp [Real.pi_ne_zero]

/-- The order-uniform `t^(-1/3)` bound holds for every order at least `t`.
The upper edge restriction is needed only in the subsequent corollary that
places the order in the usual Airy window. -/
theorem norm_besselJZ_two_mul_le_of_order_ge (i : ℤ) {t : ℝ} (ht : 1 ≤ t)
    (hn : t ≤ (i : ℝ)) :
    ‖besselJZ i (2 * t)‖ ≤
      ((5 + 4 * Real.sqrt Real.pi) / Real.pi) * t ^ (-1 / 3 : ℝ) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let δ : ℝ := t ^ (-1 / 3 : ℝ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos ht0 _
  have hδpow : δ ^ 3 = t⁻¹ := by
    dsimp [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num [Real.rpow_neg_one]
  have hδcube : t * δ ^ 3 = 1 := by
    rw [hδpow, mul_inv_cancel₀ ht0.ne']
  have hδprod : (t * δ) * δ ^ 2 = 1 := by
    calc
      (t * δ) * δ ^ 2 = t * δ ^ 3 := by ring
      _ = 1 := hδcube
  have htδ : t * δ = (δ ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left hδprod
  have hδ1 : δ ≤ 1 := by
    calc
      δ = t ^ (-1 / 3 : ℝ) := rfl
      _ ≤ t ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
      _ = 1 := Real.rpow_zero t
  have hδπ : δ ≤ Real.pi / 2 := by
    have hp := Real.pi_gt_three
    linarith
  have hhalf := norm_integral_besselPhase_zero_pi_le (i : ℝ) δ t ht0 hn hδ hδπ
  have hJ := norm_besselJZ_two_mul_le_zero_pi i hhalf
  have hM : 0 < (4 / Real.pi) * t * δ := by positivity
  have hq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hqsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hsqrt : Real.sqrt ((4 / Real.pi) * t * δ) =
      2 / (Real.sqrt Real.pi * δ) := by
    apply (Real.sqrt_eq_iff_mul_self_eq hM.le (by positivity)).2
    rw [show (4 / Real.pi) * t * δ = (4 / Real.pi) * (t * δ) by ring, htδ]
    field_simp [Real.pi_ne_zero, hq.ne', hδ.ne']
    nlinarith
  have hmid : 8 / Real.sqrt ((4 / Real.pi) * t * δ) = 4 * Real.sqrt Real.pi * δ := by
    rw [hsqrt]
    field_simp [hq.ne', hδ.ne']
    ring
  have ht_inv_le : t⁻¹ ≤ δ := by
    calc
      t⁻¹ = t ^ (-1 : ℝ) := (Real.rpow_neg_one t).symm
      _ ≤ t ^ (-1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
      _ = δ := rfl
  have hfour : 4 / t ≤ 4 * δ := by
    have h := mul_le_mul_of_nonneg_left ht_inv_le (by norm_num : (0 : ℝ) ≤ 4)
    simpa [div_eq_mul_inv] using h
  rw [hmid] at hJ
  apply hJ.trans
  have hmain : δ + 4 * Real.sqrt Real.pi * δ + 4 / t ≤
      (5 + 4 * Real.sqrt Real.pi) * δ := by
    nlinarith
  calc
    (δ + 4 * Real.sqrt Real.pi * δ + 4 / t) / Real.pi ≤
        ((5 + 4 * Real.sqrt Real.pi) * δ) / Real.pi :=
      div_le_div_of_nonneg_right hmain Real.pi_pos.le
    _ = ((5 + 4 * Real.sqrt Real.pi) / Real.pi) * t ^ (-1 / 3 : ℝ) := by
      dsimp [δ]
      ring

/-- An order in the usual positive Airy window is at least `t`. -/
lemma order_ge_of_mem_edge {i : ℤ} {t : ℝ} (ht : 1 ≤ t)
    (hi : |(i : ℝ) - 2 * t| ≤ t ^ (1 / 3 : ℝ)) : t ≤ (i : ℝ) := by
  have hs_le : t ^ (1 / 3 : ℝ) ≤ t := by
    calc
      t ^ (1 / 3 : ℝ) ≤ t ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
      _ = t := Real.rpow_one t
  have hlo := neg_le_of_abs_le hi
  nlinarith

/-- **Uniform Airy-scale Bessel bound.**  In the complete edge regime
`|i - 2t| ≤ t^(1/3)`, the Bessel value is `O(t^(-1/3))` with an explicit
constant.  This estimate does not follow from the earlier fixed-order
`O(x^(-1/2))` result, whose constant grows with the order. -/
theorem norm_besselJZ_two_mul_le_edge (i : ℤ) {t : ℝ} (ht : 1 ≤ t)
    (hi : |(i : ℝ) - 2 * t| ≤ t ^ (1 / 3 : ℝ)) :
    ‖besselJZ i (2 * t)‖ ≤
      ((5 + 4 * Real.sqrt Real.pi) / Real.pi) * t ^ (-1 / 3 : ℝ) :=
  norm_besselJZ_two_mul_le_of_order_ge i ht (order_ge_of_mem_edge ht hi)

/-- Natural-order form of the Airy-window estimate. -/
theorem norm_besselJ_two_mul_le_edge (k : ℕ) {t : ℝ} (ht : 1 ≤ t)
    (hk : |(k : ℝ) - 2 * t| ≤ t ^ (1 / 3 : ℝ)) :
    ‖besselJ k (2 * t)‖ ≤
      ((5 + 4 * Real.sqrt Real.pi) / Real.pi) * t ^ (-1 / 3 : ℝ) := by
  change ‖besselJZ (k : ℤ) (2 * t)‖ ≤ _
  exact norm_besselJZ_two_mul_le_edge (k : ℤ) ht (by exact_mod_cast hk)

/-- Negation preserves the norm of every integer-order Bessel value. -/
lemma norm_besselJZ_neg (i : ℤ) (x : ℝ) : ‖besselJZ (-i) x‖ = ‖besselJZ i x‖ := by
  cases i with
  | ofNat n =>
      rw [show -(Int.ofNat n) = -(n : ℤ) by rfl, besselJZ_neg_natCast]
      change ‖(-1 : ℝ) ^ n * besselJ n x‖ = ‖besselJ n x‖
      simp
  | negSucc n =>
      change ‖besselJ (n + 1) x‖ = ‖(-1 : ℝ) ^ (n + 1) * besselJ (n + 1) x‖
      simp

/-- Reflected Airy-window estimate near order `-2t`. -/
theorem norm_besselJZ_two_mul_le_neg_edge (i : ℤ) {t : ℝ} (ht : 1 ≤ t)
    (hi : |(i : ℝ) + 2 * t| ≤ t ^ (1 / 3 : ℝ)) :
    ‖besselJZ i (2 * t)‖ ≤
      ((5 + 4 * Real.sqrt Real.pi) / Real.pi) * t ^ (-1 / 3 : ℝ) := by
  have hi' : |((-i : ℤ) : ℝ) - 2 * t| ≤ t ^ (1 / 3 : ℝ) := by
    have hc : ((-i : ℤ) : ℝ) = -(i : ℝ) := by push_cast; rfl
    rw [hc, show -(i : ℝ) - 2 * t = -((i : ℝ) + 2 * t) by ring, abs_neg]
    exact hi
  calc
    ‖besselJZ i (2 * t)‖ = ‖besselJZ (-i) (2 * t)‖ := (norm_besselJZ_neg i _).symm
    _ ≤ _ := norm_besselJZ_two_mul_le_edge (-i) ht hi'

end LargestTypicalDegrees
