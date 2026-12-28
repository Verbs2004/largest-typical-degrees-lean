/-
Stationary-phase bound below the positive Bessel edge.

In the paper's notation `b = sqrt ((2*t - i)/t)`.  The phase derivative has
the exact half-angle form `4*t*(b^2/4 - sin(θ/2)^2)`, which avoids any
inverse-trigonometric change of variables.
-/
import BesselEdge

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Half-period stationary-phase estimate below the edge. -/
theorem norm_integral_besselPhase_below_edge
    (n b t : ℝ) (hn : n = 2 * t - t * b ^ 2)
    (hb : 0 < b) (hbπ : b ≤ Real.pi / 8) (htb : 1 < t * b ^ 3) :
    ‖∫ θ in 0..Real.pi,
      Complex.exp (((2 * t * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)‖ ≤
      8 / ((3 / 4 : ℝ) * t * b ^ 2) +
        8 / Real.sqrt ((2 / Real.pi) * t * b) + 4 / t := by
  have hb1 : b < 1 := by
    have hp := Real.pi_le_four
    linarith
  have ht : 1 < t := by
    have hb3 : b ^ 3 ≤ 1 := by nlinarith [sq_nonneg b]
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_right hn (show 0 ≤ b ^ 3 by positivity)
    nlinarith
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hnt : t < n := by
    rw [hn]
    nlinarith [sq_nonneg b]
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
  have hphase (θ : ℝ) : fp θ = 4 * t * (b ^ 2 / 4 - Real.sin (θ / 2) ^ 2) := by
    have htrig := Real.sin_sq_eq_half_sub (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at htrig
    dsimp [fp]
    rw [hn]
    linear_combination 4 * t * htrig
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have hm0 : 0 < (3 / 4 : ℝ) * t * b ^ 2 := by positivity
  have hleft : ‖∫ θ in 0..b / 2, Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      4 / ((3 / 4 : ℝ) * t * b ^ 2) := by
    apply norm_integral_cexp_le_of_concave f fp fpp (by positivity) hm0
    · intro θ hθ
      exact hf θ
    · intro θ hθ
      exact hfp θ
    · exact hfppcont.continuousOn
    · intro θ hθ
      rw [Set.uIcc_of_le (show 0 ≤ b / 2 by positivity)] at hθ
      have hθ0 : 0 ≤ θ := hθ.1
      have hθb : θ ≤ b / 2 := hθ.2
      have hs0 : 0 ≤ Real.sin (θ / 2) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        have hp := Real.pi_gt_three
        linarith
      have hs := Real.sin_le (show 0 ≤ θ / 2 by positivity)
      have hsquare : Real.sin (θ / 2) ^ 2 ≤ (b / 4) ^ 2 := by
        nlinarith
      have hnonneg : 0 ≤ fp θ := by
        rw [hphase]
        nlinarith
      rw [abs_of_nonneg hnonneg, hphase]
      nlinarith
    · intro θ hθ
      rw [Set.uIcc_of_le (show 0 ≤ b / 2 by positivity)] at hθ
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by
        have hp := Real.pi_gt_three
        linarith [hθ.2, hbπ])
      dsimp [fpp]
      nlinarith
  have hM : 0 < (2 / Real.pi) * t * b := by positivity
  have hmiddle : ‖∫ θ in b / 2..4 * b, Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      8 / Real.sqrt ((2 / Real.pi) * t * b) := by
    apply norm_integral_cexp_le_eight_div_sqrt f fp fpp (by nlinarith) hM
    · intro θ hθ
      exact hf θ
    · intro θ hθ
      exact hfp θ
    · exact hfppcont.continuousOn
    · intro θ hθ
      rw [Set.uIcc_of_le (show b / 2 ≤ 4 * b by nlinarith)] at hθ
      have hθ0 : 0 ≤ θ := (by positivity : 0 ≤ b / 2).trans hθ.1
      have hθπ : θ ≤ Real.pi / 2 := by
        have h4 : 4 * b ≤ Real.pi / 2 := by linarith
        exact hθ.2.trans h4
      have hs := Real.mul_le_sin hθ0 hθπ
      have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * t by positivity)
      dsimp [fpp]
      calc
        (2 / Real.pi) * t * b = 2 * t * (2 / Real.pi * (b / 2)) := by ring
        _ ≤ 2 * t * (2 / Real.pi * θ) := by gcongr; exact hθ.1
        _ ≤ 2 * t * Real.sin θ := hmul
        _ = -(-(2 * t) * Real.sin θ) := by ring
  have hright : ‖∫ θ in 4 * b..Real.pi / 2, Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      4 / ((3 / 4 : ℝ) * t * b ^ 2) := by
    apply norm_integral_cexp_le_of_concave f fp fpp (by linarith) hm0
    · intro θ hθ
      exact hf θ
    · intro θ hθ
      exact hfp θ
    · exact hfppcont.continuousOn
    · intro θ hθ
      rw [Set.uIcc_of_le (show 4 * b ≤ Real.pi / 2 by linarith)] at hθ
      have hθ0 : 0 ≤ θ := (by positivity : 0 ≤ 4 * b).trans hθ.1
      have hlin := Real.mul_le_sin (show 0 ≤ θ / 2 by positivity)
        (show θ / 2 ≤ Real.pi / 2 by linarith [hθ.2])
      have hbθ : b ≤ θ / Real.pi := by
        apply (le_div_iff₀ Real.pi_pos).2
        have hp := Real.pi_le_four
        nlinarith [hθ.1]
      have hθπ : θ / Real.pi ≤ Real.sin (θ / 2) := by
        convert hlin using 1; ring
      have hs0 : 0 ≤ Real.sin (θ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [hθ.2, Real.pi_pos])
      have hsquare : b ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
        nlinarith
      have hnonpos : fp θ ≤ 0 := by
        rw [hphase]
        nlinarith
      rw [abs_of_nonpos hnonpos, hphase]
      nlinarith
    · intro θ hθ
      rw [Set.uIcc_of_le (show 4 * b ≤ Real.pi / 2 by linarith)] at hθ
      have hθ0 : 0 ≤ θ := (by positivity : 0 ≤ 4 * b).trans hθ.1
      have hθpi : θ ≤ Real.pi := by linarith [hθ.2, Real.pi_pos]
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
      dsimp [fpp]
      nlinarith
  have houter : ‖∫ θ in Real.pi / 2..Real.pi, Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      4 / t := by
    apply norm_integral_cexp_le_of_concave f fp fpp
      (show Real.pi / 2 ≤ Real.pi by linarith [Real.pi_pos]) ht0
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
  have hInt (a c : ℝ) : IntervalIntegrable F volume a c := hF.intervalIntegrable _ _
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hInt 0 (b / 2)) (hInt (b / 2) (4 * b))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hInt 0 (4 * b)) (hInt (4 * b) (Real.pi / 2))
  have hs3 := intervalIntegral.integral_add_adjacent_intervals
    (hInt 0 (Real.pi / 2)) (hInt (Real.pi / 2) Real.pi)
  change ‖∫ θ in 0..Real.pi, F θ‖ ≤ _
  rw [← hs3, ← hs2, ← hs1]
  calc
    ‖((∫ θ in 0..b / 2, F θ) + (∫ θ in b / 2..4 * b, F θ)) +
        (∫ θ in 4 * b..Real.pi / 2, F θ) + ∫ θ in Real.pi / 2..Real.pi, F θ‖ ≤
      (‖∫ θ in 0..b / 2, F θ‖ + ‖∫ θ in b / 2..4 * b, F θ‖) +
        ‖∫ θ in 4 * b..Real.pi / 2, F θ‖ + ‖∫ θ in Real.pi / 2..Real.pi, F θ‖ := by
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ (4 / ((3 / 4 : ℝ) * t * b ^ 2) + 8 / Real.sqrt ((2 / Real.pi) * t * b)) +
        4 / ((3 / 4 : ℝ) * t * b ^ 2) + 4 / t := by
      exact add_le_add (add_le_add (add_le_add hleft hmiddle) hright) houter
    _ = 8 / ((3 / 4 : ℝ) * t * b ^ 2) +
        8 / Real.sqrt ((2 / Real.pi) * t * b) + 4 / t := by ring

/-- Explicit below-edge Bessel estimate.  With `d = 2*t - i = t*b^2`, the
right-hand side is a constant times `(t*d)^(-1/4)`. -/
theorem norm_besselJZ_two_mul_le_below_edge (i : ℤ) {b t : ℝ}
    (hi : (i : ℝ) = 2 * t - t * b ^ 2)
    (hb : 0 < b) (hbπ : b ≤ Real.pi / 8) (htb : 1 < t * b ^ 3) :
    ‖besselJZ i (2 * t)‖ ≤
      ((32 / 3 : ℝ) + 8 * Real.sqrt (Real.pi / 2) + 4) / Real.pi /
        Real.sqrt (t * b) := by
  have hb1 : b < 1 := by have := Real.pi_le_four; linarith
  have ht : 1 < t := by
    have hb3 : b ^ 3 ≤ 1 := by nlinarith [sq_nonneg b]
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_right hn (show 0 ≤ b ^ 3 by positivity)
    nlinarith
  have ht0 : 0 < t := zero_lt_one.trans ht
  have htb0 : 0 < t * b := mul_pos ht0 hb
  have hq : 0 < Real.sqrt (t * b) := Real.sqrt_pos.mpr htb0
  have hJ := norm_besselJZ_two_mul_le_zero_pi i
    (norm_integral_besselPhase_below_edge (i : ℝ) b t hi hb hbπ htb)
  apply hJ.trans
  have habsorb : Real.sqrt (t * b) ≤ t * b ^ 2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt htb0.le]
    have hm := mul_le_mul_of_nonneg_left htb.le htb0.le
    nlinarith
  have hfirst : 8 / ((3 / 4 : ℝ) * t * b ^ 2) ≤
      (32 / 3 : ℝ) / Real.sqrt (t * b) := by
    have hd := one_div_le_one_div_of_le hq habsorb
    calc
      8 / ((3 / 4 : ℝ) * t * b ^ 2) = (32 / 3 : ℝ) * (1 / (t * b ^ 2)) := by
        field_simp [ht0.ne', hb.ne']
        ring
      _ ≤ (32 / 3 : ℝ) * (1 / Real.sqrt (t * b)) := by gcongr
      _ = (32 / 3 : ℝ) / Real.sqrt (t * b) := by ring
  have hsqrtM : Real.sqrt ((2 / Real.pi) * t * b) =
      Real.sqrt (2 / Real.pi) * Real.sqrt (t * b) := by
    rw [show (2 / Real.pi) * t * b = (2 / Real.pi) * (t * b) by ring,
      Real.sqrt_mul (by positivity)]
  have hconst : Real.sqrt (2 / Real.pi) * Real.sqrt (Real.pi / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero]]
    exact Real.sqrt_one
  have hmid : 8 / Real.sqrt ((2 / Real.pi) * t * b) =
      (8 * Real.sqrt (Real.pi / 2)) / Real.sqrt (t * b) := by
    rw [hsqrtM]
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 / Real.pi), hq.ne',
      Real.sqrt_ne_zero'.mpr (by positivity : 0 < Real.pi / 2)]
    rw [hconst]
  have hqt : Real.sqrt (t * b) ≤ t := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact ht0.le
    · have htb_le : t * b ≤ t := by nlinarith
      nlinarith
  have houter : 4 / t ≤ 4 / Real.sqrt (t * b) := by
    have hd := one_div_le_one_div_of_le hq hqt
    gcongr
  calc
    (8 / ((3 / 4 : ℝ) * t * b ^ 2) + 8 / Real.sqrt ((2 / Real.pi) * t * b) + 4 / t) /
        Real.pi ≤
      (((32 / 3 : ℝ) / Real.sqrt (t * b)) +
        (8 * Real.sqrt (Real.pi / 2)) / Real.sqrt (t * b) + 4 / Real.sqrt (t * b)) /
        Real.pi := by
      exact div_le_div_of_nonneg_right
        (add_le_add (add_le_add hfirst hmid.le) houter) Real.pi_pos.le
    _ = (((32 / 3 : ℝ) + 8 * Real.sqrt (Real.pi / 2) + 4) /
        Real.sqrt (t * b)) / Real.pi := by ring
    _ = ((32 / 3 : ℝ) + 8 * Real.sqrt (Real.pi / 2) + 4) / Real.pi /
        Real.sqrt (t * b) := by ring

/-- Fourth-root form of `norm_besselJZ_two_mul_le_below_edge`.  If
`d = 2*t - i = t*b^2`, then `t*d = (t*b)^2`, so this is exactly the paper's
`(t*d)^(-1/4)` scale. -/
theorem norm_besselJZ_two_mul_le_below_edge_fourth_root (i : ℤ) {b t : ℝ}
    (hi : (i : ℝ) = 2 * t - t * b ^ 2)
    (hb : 0 < b) (hbπ : b ≤ Real.pi / 8) (htb : 1 < t * b ^ 3) :
    ‖besselJZ i (2 * t)‖ ≤
      ((32 / 3 : ℝ) + 8 * Real.sqrt (Real.pi / 2) + 4) / Real.pi /
        Real.sqrt (Real.sqrt (t * (2 * t - (i : ℝ)))) := by
  have hb1 : b < 1 := by have := Real.pi_le_four; linarith
  have ht : 1 < t := by
    have hb3 : b ^ 3 ≤ 1 := by nlinarith [sq_nonneg b]
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_right hn (show 0 ≤ b ^ 3 by positivity)
    nlinarith
  have ht0 : 0 < t := zero_lt_one.trans ht
  have htb0 : 0 < t * b := mul_pos ht0 hb
  apply (norm_besselJZ_two_mul_le_below_edge i hi hb hbπ htb).trans_eq
  rw [hi]
  congr 2
  rw [show 2 * t - (2 * t - t * b ^ 2) = t * b ^ 2 by ring,
    show t * (t * b ^ 2) = (t * b) ^ 2 by ring, Real.sqrt_sq htb0.le]

/-- Distance-variable form of the below-edge estimate.  Here `d = 2t-i`,
so the denominator is literally `√√(t*d)`. -/
theorem norm_besselJZ_two_mul_le_below_edge_of_dist (i : ℤ) {t d : ℝ}
    (ht : 1 ≤ t) (hi : (i : ℝ) = 2 * t - d) (hd : 0 < d)
    (hdπ : d / t ≤ (Real.pi / 8) ^ 2) (hdaway : t ^ (1 / 3 : ℝ) < d) :
    ‖besselJZ i (2 * t)‖ ≤
      ((32 / 3 : ℝ) + 8 * Real.sqrt (Real.pi / 2) + 4) / Real.pi /
        Real.sqrt (Real.sqrt (t * d)) := by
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
  have hi' : (i : ℝ) = 2 * t - t * b ^ 2 := by rw [hb2, hi]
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
  apply (norm_besselJZ_two_mul_le_below_edge_fourth_root i hi' hb hbπ htb).trans_eq
  rw [hi, sub_sub_cancel]

end LargestTypicalDegrees
