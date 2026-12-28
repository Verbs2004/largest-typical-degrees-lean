/-
Amplitude-weighted above-edge estimate for the Bessel derivative.
-/
import BesselAboveEdgeDerivativeRight

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Explicit constant in the above-edge derivative estimate. -/
noncomputable def aboveEdgeDerivativeConst : ℝ := 50 + Real.pi / 2

lemma aboveEdgeDerivativeConst_pos : 0 < aboveEdgeDerivativeConst := by
  dsimp [aboveEdgeDerivativeConst]
  positivity

/-- Weighted nonstationary estimate above the positive Bessel edge. -/
theorem norm_integral_sin_mul_cexp_above_edge
    (n b t : ℝ) (hn : n = 2 * t + t * b ^ 2)
    (hb : 0 < b) (hbπ : b ≤ Real.pi / 8) (htb : 1 < t * b ^ 3) :
    ‖∫ θ in 0..Real.pi, (Real.sin θ : ℂ) *
      Complex.exp (((2 * t * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)‖ ≤
      aboveEdgeDerivativeConst * (b / Real.sqrt (t * b)) := by
  have hb1 : b < 1 := by have hp := Real.pi_le_four; linarith
  have ht : 1 < t := by
    have hb3 : b ^ 3 ≤ 1 := by nlinarith [sq_nonneg b]
    by_contra! hn'
    have hm := mul_le_mul_of_nonneg_right hn' (show 0 ≤ b ^ 3 by positivity)
    nlinarith
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hnt : t < n := by rw [hn]; nlinarith [sq_nonneg b]
  have htb0 : 0 < t * b := mul_pos ht0 hb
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
  have hfppcont : Continuous fpp := by dsimp [fpp]; fun_prop
  have hphase (θ : ℝ) : fp θ = -4 * t * Real.sin (θ / 2) ^ 2 - t * b ^ 2 := by
    have htrig := Real.sin_sq_eq_half_sub (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at htrig
    dsimp [fp]
    rw [hn]
    linear_combination 4 * t * htrig
  have hA0 (a c : ℝ) (ha0 : 0 ≤ a) (hac : a ≤ c) (hacπ : c ≤ Real.pi) :
      ∀ θ ∈ Set.uIcc a c, 0 ≤ Real.sin θ := by
    intro θ hθ
    rw [Set.uIcc_of_le hac] at hθ
    exact Real.sin_nonneg_of_nonneg_of_le_pi (ha0.trans hθ.1) (hθ.2.trans hacπ)
  have hA'b (a c : ℝ) : ∀ θ ∈ Set.uIcc a c, |Real.cos θ| ≤ 1 := by
    intro θ hθ
    exact Real.abs_cos_le_one θ
  have hm0 : 0 < t * b ^ 2 := mul_pos ht0 (sq_pos_of_pos hb)
  have hleft : ‖∫ θ in 0..b, (Real.sin θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      (4 * b + 1 * (b - 0)) / (t * b ^ 2) := by
    apply norm_integral_mul_cexp_le_of_concave f fp fpp Real.sin Real.cos
      (a := 0) (b := b) (m := t * b ^ 2) (Amax := b) (B := 1)
      hb.le hm0 hb.le (by norm_num)
    · intro θ hθ
      exact hf θ
    · intro θ hθ
      exact hfp θ
    · exact hfppcont.continuousOn
    · intro θ hθ
      exact Real.hasDerivAt_sin θ
    · exact Real.continuous_cos.continuousOn
    · intro θ hθ
      have hnonpos : fp θ ≤ 0 := by
        rw [hphase]
        nlinarith [mul_nonneg (show 0 ≤ 4 * t by positivity) (sq_nonneg (Real.sin (θ / 2))),
          mul_nonneg ht0.le (sq_nonneg b)]
      rw [abs_of_nonpos hnonpos, hphase]
      nlinarith [mul_nonneg (show 0 ≤ 4 * t by positivity) (sq_nonneg (Real.sin (θ / 2)))]
    · intro θ hθ
      rw [Set.uIcc_of_le hb.le] at hθ
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
        (hθ.2.trans (hbπ.trans (by linarith [Real.pi_pos])))
      dsimp [fpp]
      nlinarith
    · exact hA0 0 b (by norm_num) hb.le (by linarith [Real.pi_pos, hbπ])
    · intro θ hθ
      rw [Set.uIcc_of_le hb.le] at hθ
      exact (Real.sin_le hθ.1).trans hθ.2
    · exact hA'b 0 b
  have hright : ‖∫ θ in b..Real.pi / 2, (Real.sin θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      (41 : ℝ) * (1 / (t * b)) := by
    simpa only [f] using norm_integral_sin_mul_cexp_above_right n b t hn hb hbπ htb
  have houter : ‖∫ θ in Real.pi / 2..Real.pi, (Real.sin θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      (4 * 1 + 1 * (Real.pi - Real.pi / 2)) / t := by
    apply norm_integral_mul_cexp_le_of_concave f fp fpp Real.sin Real.cos
      (a := Real.pi / 2) (b := Real.pi) (m := t) (Amax := 1) (B := 1)
      (show Real.pi / 2 ≤ Real.pi by linarith [Real.pi_pos]) ht0 (by positivity) (by norm_num)
    · intro θ hθ
      exact hf θ
    · intro θ hθ
      exact hfp θ
    · exact hfppcont.continuousOn
    · intro θ hθ
      exact Real.hasDerivAt_sin θ
    · exact Real.continuous_cos.continuousOn
    · intro θ hθ
      rw [Set.uIcc_of_le (show Real.pi / 2 ≤ Real.pi by linarith [Real.pi_pos])] at hθ
      have hθpi : θ ≤ Real.pi := hθ.2
      have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1
        (by linarith [Real.pi_pos] : θ ≤ Real.pi + Real.pi / 2)
      have hnonpos : fp θ ≤ 0 := by dsimp [fp]; nlinarith
      rw [abs_of_nonpos hnonpos]
      dsimp [fp]
      nlinarith
    · intro θ hθ
      rw [Set.uIcc_of_le (show Real.pi / 2 ≤ Real.pi by linarith [Real.pi_pos])] at hθ
      have hθ0 : 0 ≤ θ := by linarith [hθ.1, Real.pi_pos]
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθ.2
      dsimp [fpp]
      nlinarith
    · exact hA0 (Real.pi / 2) Real.pi (by positivity) (by linarith [Real.pi_pos]) le_rfl
    · intro θ hθ
      exact Real.sin_le_one θ
    · exact hA'b (Real.pi / 2) Real.pi
  simp only [one_mul, mul_one] at hleft houter
  have hq : 0 < Real.sqrt (t * b) := Real.sqrt_pos.mpr htb0
  have hsqrt_le : Real.sqrt (t * b) ≤ t * b ^ 2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt htb0.le]
    have hm := mul_le_mul_of_nonneg_left htb.le htb0.le
    nlinarith
  have hinv1 : 1 / (t * b) ≤ b / Real.sqrt (t * b) := by
    apply (div_le_div_iff₀ htb0 hq).2
    calc
      1 * Real.sqrt (t * b) = Real.sqrt (t * b) := one_mul _
      _ ≤ t * b ^ 2 := hsqrt_le
      _ = b * (t * b) := by ring
  have hinv0 : 1 / t ≤ 1 / (t * b) := by
    apply one_div_le_one_div_of_le htb0
    nlinarith
  have hleft' : ‖∫ θ in 0..b, (Real.sin θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      (5 : ℝ) * (b / Real.sqrt (t * b)) := by
    apply hleft.trans
    calc
      (4 * b + (b - 0)) / (t * b ^ 2) = (5 : ℝ) * (1 / (t * b)) := by
        field_simp [ht0.ne', hb.ne']
        ring
      _ ≤ (5 : ℝ) * (b / Real.sqrt (t * b)) :=
        mul_le_mul_of_nonneg_left hinv1 (by norm_num)
  have hright' : ‖∫ θ in b..Real.pi / 2, (Real.sin θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      (41 : ℝ) * (b / Real.sqrt (t * b)) :=
    hright.trans (mul_le_mul_of_nonneg_left hinv1 (by norm_num))
  have houter' : ‖∫ θ in Real.pi / 2..Real.pi, (Real.sin θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      ((8 + Real.pi) / 2 : ℝ) * (b / Real.sqrt (t * b)) := by
    apply houter.trans
    calc
      (4 + (Real.pi - Real.pi / 2)) / t = ((8 + Real.pi) / 2 : ℝ) * (1 / t) := by ring
      _ ≤ ((8 + Real.pi) / 2 : ℝ) * (1 / (t * b)) :=
        mul_le_mul_of_nonneg_left hinv0 (by positivity)
      _ ≤ ((8 + Real.pi) / 2 : ℝ) * (b / Real.sqrt (t * b)) :=
        mul_le_mul_of_nonneg_left hinv1 (by positivity)
  let F : ℝ → ℂ := fun θ => (Real.sin θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)
  have hF : Continuous F := by dsimp [F, f]; fun_prop
  have hInt (a c : ℝ) : IntervalIntegrable F volume a c := hF.intervalIntegrable _ _
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hInt 0 b) (hInt b (Real.pi / 2))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hInt 0 (Real.pi / 2)) (hInt (Real.pi / 2) Real.pi)
  change ‖∫ θ in 0..Real.pi, F θ‖ ≤ _
  rw [← hs2, ← hs1]
  calc
    ‖(∫ θ in 0..b, F θ) + (∫ θ in b..Real.pi / 2, F θ) +
        ∫ θ in Real.pi / 2..Real.pi, F θ‖ ≤
      (‖∫ θ in 0..b, F θ‖ + ‖∫ θ in b..Real.pi / 2, F θ‖) +
        ‖∫ θ in Real.pi / 2..Real.pi, F θ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (5 : ℝ) * (b / Real.sqrt (t * b)) +
        (41 : ℝ) * (b / Real.sqrt (t * b)) +
        ((8 + Real.pi) / 2 : ℝ) * (b / Real.sqrt (t * b)) :=
      add_le_add (add_le_add hleft' hright') houter'
    _ = aboveEdgeDerivativeConst * (b / Real.sqrt (t * b)) := by
      dsimp [aboveEdgeDerivativeConst]
      ring

/-- Explicit above-edge estimate for the actual real Bessel derivative. -/
theorem norm_besselPrimeZ_two_mul_le_above_edge (i : ℤ) {b t : ℝ}
    (hi : (i : ℝ) = 2 * t + t * b ^ 2)
    (hb : 0 < b) (hbπ : b ≤ Real.pi / 8) (htb : 1 < t * b ^ 3) :
    ‖besselPrimeZ i (2 * t)‖ ≤
      aboveEdgeDerivativeConst / Real.pi * (b / Real.sqrt (t * b)) := by
  have hI : (∫ θ in 0..Real.pi, (Real.sin θ : ℂ) * Complex.I *
      Complex.exp (((2 * t * Real.sin θ - (i : ℝ) * θ : ℝ) : ℂ) * Complex.I)) =
      Complex.I * ∫ θ in 0..Real.pi, (Real.sin θ : ℂ) *
        Complex.exp (((2 * t * Real.sin θ - (i : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ hθ
    ring
  have hnorm : ‖∫ θ in 0..Real.pi, (Real.sin θ : ℂ) * Complex.I *
      Complex.exp (((2 * t * Real.sin θ - (i : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ =
      ‖∫ θ in 0..Real.pi, (Real.sin θ : ℂ) *
        Complex.exp (((2 * t * Real.sin θ - (i : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ := by
    rw [hI, norm_mul, Complex.norm_I, one_mul]
  have hB := norm_besselPrimeZC_two_mul_le_zero_pi i (B :=
    aboveEdgeDerivativeConst * (b / Real.sqrt (t * b))) (by
      rw [hnorm]
      exact norm_integral_sin_mul_cexp_above_edge (i : ℝ) b t hi hb hbπ htb)
  calc
    ‖besselPrimeZ i (2 * t)‖ ≤ ‖besselPrimeZC i (2 * t)‖ :=
      norm_besselPrimeZ_le_norm_besselPrimeZC i (2 * t)
    _ ≤ aboveEdgeDerivativeConst * (b / Real.sqrt (t * b)) / Real.pi := hB
    _ = aboveEdgeDerivativeConst / Real.pi * (b / Real.sqrt (t * b)) := by ring

/-- Distance-variable above-edge estimate, with `d = i-2t` and scale
`t^(-3/4) * d^(1/4)`. -/
theorem norm_besselPrimeZ_two_mul_le_above_edge_of_dist (i : ℤ) {t d : ℝ}
    (ht : 1 ≤ t) (hi : (i : ℝ) = 2 * t + d) (hd : 0 < d)
    (hdπ : d / t ≤ (Real.pi / 8) ^ 2) (hdaway : t ^ (1 / 3 : ℝ) < d) :
    ‖besselPrimeZ i (2 * t)‖ ≤ aboveEdgeDerivativeConst / Real.pi *
      (Real.sqrt (Real.sqrt (d / t)) / Real.sqrt t) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let b : ℝ := Real.sqrt (d / t)
  have hb : 0 < b := Real.sqrt_pos.mpr (div_pos hd ht0)
  have hb2 : t * b ^ 2 = d := by
    dsimp [b]
    rw [Real.sq_sqrt (div_nonneg hd.le ht0.le)]
    field_simp [ht0.ne']
  have hb2' : b ^ 2 = d / t := by
    apply (mul_left_cancel₀ ht0.ne')
    rw [hb2]
    field_simp [ht0.ne']
  have hi' : (i : ℝ) = 2 * t + t * b ^ 2 := by rw [hb2, hi]
  have hbπ : b ≤ Real.pi / 8 := by
    calc
      b = Real.sqrt (d / t) := rfl
      _ ≤ Real.sqrt ((Real.pi / 8) ^ 2) := Real.sqrt_le_sqrt hdπ
      _ = Real.pi / 8 := Real.sqrt_sq (by positivity)
  have hcuberoot : (t ^ (1 / 3 : ℝ)) ^ 3 = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  have hd3 : t < d ^ 3 := by
    rw [← hcuberoot]
    exact pow_lt_pow_left₀ hdaway (Real.rpow_pos_of_pos ht0 _).le (by norm_num)
  have hq2 : 1 < (t * b ^ 3) ^ 2 := by
    have heq : (t * b ^ 3) ^ 2 = d ^ 3 / t := by
      calc
        (t * b ^ 3) ^ 2 = t ^ 2 * (b ^ 2) ^ 3 := by ring
        _ = t ^ 2 * (d / t) ^ 3 := by rw [hb2']
        _ = d ^ 3 / t := by field_simp [ht0.ne']
    rw [heq]
    apply (lt_div_iff₀ ht0).2
    simpa using hd3
  have htb : 1 < t * b ^ 3 := by
    have hq0 : 0 < t * b ^ 3 := by positivity
    nlinarith
  have htb0 : 0 < t * b := mul_pos ht0 hb
  have hscale : b / Real.sqrt (t * b) = Real.sqrt b / Real.sqrt t := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow, div_pow, Real.sq_sqrt htb0.le, Real.sq_sqrt hb.le,
      Real.sq_sqrt ht0.le]
    field_simp [ht0.ne', hb.ne']
  calc
    ‖besselPrimeZ i (2 * t)‖ ≤ aboveEdgeDerivativeConst / Real.pi *
        (b / Real.sqrt (t * b)) :=
      norm_besselPrimeZ_two_mul_le_above_edge i hi' hb hbπ htb
    _ = aboveEdgeDerivativeConst / Real.pi *
        (Real.sqrt (Real.sqrt (d / t)) / Real.sqrt t) := by
      rw [hscale]

end LargestTypicalDegrees
