/-
Central-band and nonstationary-tail estimate near the Bessel edge.
-/
import BesselBelowEdgeDerivativeRight

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Explicit constant in the central-band derivative estimate. -/
noncomputable def nearEdgeDerivativeConst : ℝ := 341 / 9 + Real.pi / 2

lemma nearEdgeDerivativeConst_pos : 0 < nearEdgeDerivativeConst := by
  dsimp [nearEdgeDerivativeConst]
  positivity

/-- Derivative-phase estimate on the edge scale.  The signed upper distance
bound permits either sign of `n-2t`; the other hypotheses give `t < n`. -/
theorem norm_integral_sin_mul_cexp_near_edge
    (n b t : ℝ) (hnd : 2 * t - n ≤ t * b ^ 2)
    (hb : 0 < b) (hbπ : b ≤ Real.pi / 8) (htb : 1 ≤ t * b ^ 3) :
    ‖∫ θ in 0..Real.pi, (Real.sin θ : ℂ) *
      Complex.exp (((2 * t * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)‖ ≤
      nearEdgeDerivativeConst * b ^ 2 := by
  have hb1 : b < 1 := by have hp := Real.pi_le_four; linarith
  have ht : 1 < t := by
    have hb3 : b ^ 3 ≤ 1 := by nlinarith [sq_nonneg b]
    by_contra! hn'
    have hm := mul_le_mul_of_nonneg_right hn' (show 0 ≤ b ^ 3 by positivity)
    nlinarith
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hb2lt : b ^ 2 < 1 := by nlinarith [sq_nonneg b]
  have hnt : t < n := by
    have hm := mul_pos ht0 (sub_pos.mpr hb2lt)
    nlinarith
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
  have hA0 (a c : ℝ) (ha0 : 0 ≤ a) (hac : a ≤ c) (hacπ : c ≤ Real.pi) :
      ∀ θ ∈ Set.uIcc a c, 0 ≤ Real.sin θ := by
    intro θ hθ
    rw [Set.uIcc_of_le hac] at hθ
    exact Real.sin_nonneg_of_nonneg_of_le_pi (ha0.trans hθ.1) (hθ.2.trans hacπ)
  have hA'b (a c : ℝ) : ∀ θ ∈ Set.uIcc a c, |Real.cos θ| ≤ 1 := by
    intro θ hθ
    exact Real.abs_cos_le_one θ
  have hleft0 : ‖∫ θ in 0..4 * b, (Real.sin θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      (4 * b) * |4 * b - 0| := by
    apply norm_integral_mul_cexp_le_length f Real.sin 0 (4 * b) (4 * b) (by positivity)
    · exact HasDerivAt.continuousOn (fun θ _ => hf θ)
    · exact Real.continuous_sin.continuousOn
    · exact hA0 0 (4 * b) (by norm_num) (by positivity) (by linarith [Real.pi_pos])
    · intro θ hθ
      rw [Set.uIcc_of_le (show 0 ≤ 4 * b by positivity)] at hθ
      exact (Real.sin_le hθ.1).trans hθ.2
  have hleft : ‖∫ θ in 0..4 * b, (Real.sin θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      (16 : ℝ) * b ^ 2 := by
    apply hleft0.trans
    rw [abs_of_nonneg (by nlinarith [hb] : 0 ≤ 4 * b - 0)]
    ring_nf
    exact le_rfl
  have hright : ‖∫ θ in 4 * b..Real.pi / 2, (Real.sin θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      (161 / 9 : ℝ) * (1 / (t * b)) := by
    simpa only [f] using norm_integral_sin_mul_cexp_right_of_le n b t hnt hnd hb hbπ ht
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
  simp only [one_mul, mul_one] at houter
  have hb3 : b ^ 3 ≤ b ^ 2 := by
    have hm := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) (sub_nonpos.mpr hb1.le)
    nlinarith
  have htb2 : 1 ≤ t * b ^ 2 :=
    htb.trans (mul_le_mul_of_nonneg_left hb3 ht0.le)
  have hinv1 : 1 / (t * b) ≤ b ^ 2 := by
    apply (div_le_iff₀ htb0).2
    calc
      1 ≤ t * b ^ 3 := htb
      _ = b ^ 2 * (t * b) := by ring
  have hinv0 : 1 / t ≤ b ^ 2 := by
    apply (div_le_iff₀ ht0).2
    calc
      1 ≤ t * b ^ 2 := htb2
      _ = b ^ 2 * t := mul_comm _ _
  have hright' : ‖∫ θ in 4 * b..Real.pi / 2, (Real.sin θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      (161 / 9 : ℝ) * b ^ 2 :=
    hright.trans (mul_le_mul_of_nonneg_left hinv1 (by norm_num))
  have houter' : ‖∫ θ in Real.pi / 2..Real.pi, (Real.sin θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      ((8 + Real.pi) / 2 : ℝ) * b ^ 2 := by
    apply houter.trans
    calc
      (4 + (Real.pi - Real.pi / 2)) / t = ((8 + Real.pi) / 2 : ℝ) * (1 / t) := by ring
      _ ≤ ((8 + Real.pi) / 2 : ℝ) * b ^ 2 :=
        mul_le_mul_of_nonneg_left hinv0 (by positivity)
  let F : ℝ → ℂ := fun θ => (Real.sin θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)
  have hF : Continuous F := by dsimp [F, f]; fun_prop
  have hInt (a c : ℝ) : IntervalIntegrable F volume a c := hF.intervalIntegrable _ _
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hInt 0 (4 * b)) (hInt (4 * b) (Real.pi / 2))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hInt 0 (Real.pi / 2)) (hInt (Real.pi / 2) Real.pi)
  change ‖∫ θ in 0..Real.pi, F θ‖ ≤ _
  rw [← hs2, ← hs1]
  calc
    ‖(∫ θ in 0..4 * b, F θ) + (∫ θ in 4 * b..Real.pi / 2, F θ) +
        ∫ θ in Real.pi / 2..Real.pi, F θ‖ ≤
      (‖∫ θ in 0..4 * b, F θ‖ + ‖∫ θ in 4 * b..Real.pi / 2, F θ‖) +
        ‖∫ θ in Real.pi / 2..Real.pi, F θ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (16 : ℝ) * b ^ 2 + (161 / 9 : ℝ) * b ^ 2 +
        ((8 + Real.pi) / 2 : ℝ) * b ^ 2 :=
      add_le_add (add_le_add hleft hright') houter'
    _ = nearEdgeDerivativeConst * b ^ 2 := by
      dsimp [nearEdgeDerivativeConst]
      ring

/-- Actual real Bessel derivative estimate on the central band, using an
absolute distance bound to cover both signs. -/
theorem norm_besselPrimeZ_two_mul_le_near_edge (i : ℤ) {b t : ℝ}
    (hi : |(i : ℝ) - 2 * t| ≤ t * b ^ 2)
    (hb : 0 < b) (hbπ : b ≤ Real.pi / 8) (htb : 1 ≤ t * b ^ 3) :
    ‖besselPrimeZ i (2 * t)‖ ≤ nearEdgeDerivativeConst / Real.pi * b ^ 2 := by
  have hnd : 2 * t - (i : ℝ) ≤ t * b ^ 2 := by
    calc
      2 * t - (i : ℝ) ≤ |2 * t - (i : ℝ)| := le_abs_self _
      _ = |(i : ℝ) - 2 * t| := abs_sub_comm _ _
      _ ≤ t * b ^ 2 := hi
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
  have hB := norm_besselPrimeZC_two_mul_le_zero_pi i (B := nearEdgeDerivativeConst * b ^ 2) (by
    rw [hnorm]
    exact norm_integral_sin_mul_cexp_near_edge (i : ℝ) b t hnd hb hbπ htb)
  calc
    ‖besselPrimeZ i (2 * t)‖ ≤ ‖besselPrimeZC i (2 * t)‖ :=
      norm_besselPrimeZ_le_norm_besselPrimeZC i (2 * t)
    _ ≤ nearEdgeDerivativeConst * b ^ 2 / Real.pi := hB
    _ = nearEdgeDerivativeConst / Real.pi * b ^ 2 := by ring

/-- Power-law form of the central-band estimate.  The explicit `27 ≤ t`
hypothesis ensures `t^(-1/3) ≤ 1/3 ≤ pi/8`. -/
theorem norm_besselPrimeZ_two_mul_le_near_edge_rpow (i : ℤ) {t : ℝ}
    (ht : 27 ≤ t) (hi : |(i : ℝ) - 2 * t| ≤ t ^ (1 / 3 : ℝ)) :
    ‖besselPrimeZ i (2 * t)‖ ≤
      nearEdgeDerivativeConst / Real.pi * t ^ (-2 / 3 : ℝ) := by
  have ht0 : 0 < t := by linarith
  let b : ℝ := t ^ (-1 / 3 : ℝ)
  have hb : 0 < b := Real.rpow_pos_of_pos ht0 _
  have hb3 : b ^ 3 = t⁻¹ := by
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
    exact Real.rpow_neg_one t
  have hb2 : b ^ 2 = t ^ (-2 / 3 : ℝ) := by
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    norm_num
  have htb3 : t * b ^ 3 = 1 := by rw [hb3]; field_simp [ht0.ne']
  have htb2 : t * b ^ 2 = t ^ (1 / 3 : ℝ) := by
    calc
      t * b ^ 2 = t ^ (1 : ℝ) * t ^ (-2 / 3 : ℝ) := by rw [hb2, Real.rpow_one]
      _ = t ^ ((1 : ℝ) + (-2 / 3 : ℝ)) := by rw [Real.rpow_add ht0]
      _ = t ^ (1 / 3 : ℝ) := by norm_num
  have hb3le : b ^ 3 ≤ (1 / 3 : ℝ) ^ 3 := by
    rw [hb3]
    norm_num
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 27) ht
  have hb_le : b ≤ 1 / 3 := by
    by_contra! h
    have hc := pow_lt_pow_left₀ h (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : 3 ≠ 0)
    linarith
  have hbπ : b ≤ Real.pi / 8 := by
    have hp := Real.pi_gt_three
    linarith
  have hi' : |(i : ℝ) - 2 * t| ≤ t * b ^ 2 := by rw [htb2]; exact hi
  calc
    ‖besselPrimeZ i (2 * t)‖ ≤ nearEdgeDerivativeConst / Real.pi * b ^ 2 :=
      norm_besselPrimeZ_two_mul_le_near_edge i hi' hb hbπ htb3.ge
    _ = nearEdgeDerivativeConst / Real.pi * t ^ (-2 / 3 : ℝ) := by rw [hb2]

end LargestTypicalDegrees
