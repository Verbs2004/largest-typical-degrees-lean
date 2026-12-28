/-
Pointwise first-derivative estimate on the nonstationary right interval.
The denominator bound is quadratic in the angle, so integration by parts
produces the dyadic scale `1 / (t*b)` without a formal dyadic decomposition.
-/
import BesselDerivative

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Nonstationary right interval under an upper distance bound. -/
theorem norm_integral_sin_mul_cexp_right_of_le (n b t : ℝ)
    (hnt : t < n) (hnd : 2 * t - n ≤ t * b ^ 2)
    (hb : 0 < b) (hbπ : b ≤ Real.pi / 8) (ht : 1 < t) :
    ‖∫ θ in 4 * b..Real.pi / 2, (Real.sin θ : ℂ) *
      Complex.exp (((2 * t * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)‖ ≤
      (161 / 9 : ℝ) * (1 / (t * b)) := by
  have hb1 : b < 1 := by have hp := Real.pi_le_four; linarith
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hab : 4 * b ≤ Real.pi / 2 := by linarith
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
  have hphase (θ : ℝ) : fp θ = (2 * t - n) - 4 * t * Real.sin (θ / 2) ^ 2 := by
    have htrig := Real.sin_sq_eq_half_sub (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at htrig
    dsimp [fp]
    linear_combination 4 * t * htrig
  have hθpos (θ : ℝ) (hθ : θ ∈ Set.uIcc (4 * b) (Real.pi / 2)) : 0 < θ := by
    rw [Set.uIcc_of_le hab] at hθ
    exact (mul_pos (by norm_num) hb).trans_le hθ.1
  have hθne (θ : ℝ) (hθ : θ ∈ Set.uIcc (4 * b) (Real.pi / 2)) : θ ≠ 0 :=
    (hθpos θ hθ).ne'
  have hsin0 (θ : ℝ) (hθ : θ ∈ Set.uIcc (4 * b) (Real.pi / 2)) : 0 ≤ Real.sin θ := by
    rw [Set.uIcc_of_le hab] at hθ
    exact Real.sin_nonneg_of_nonneg_of_le_pi (hθpos θ (by rw [Set.uIcc_of_le hab]; exact hθ)).le
      (by linarith [hθ.2, Real.pi_pos])
  have hp (θ : ℝ) (hθ : θ ∈ Set.uIcc (4 * b) (Real.pi / 2)) :
      (3 / 16 : ℝ) * t * θ ^ 2 ≤ |fp θ| := by
    rw [Set.uIcc_of_le hab] at hθ
    have hθ0 : 0 ≤ θ := (hθpos θ (by rw [Set.uIcc_of_le hab]; exact hθ)).le
    have hlin := Real.mul_le_sin (show 0 ≤ θ / 2 by positivity)
      (show θ / 2 ≤ Real.pi / 2 by linarith [hθ.2])
    have hθpi : θ / Real.pi ≤ Real.sin (θ / 2) := by
      convert hlin using 1 <;> ring
    have hθ4 : θ / 4 ≤ θ / Real.pi := by
      apply (div_le_div_iff₀ (by norm_num) Real.pi_pos).2
      nlinarith [Real.pi_le_four]
    have hsin4 : θ / 4 ≤ Real.sin (θ / 2) := hθ4.trans hθpi
    have hs0 : 0 ≤ Real.sin (θ / 2) := (by positivity : 0 ≤ θ / 4).trans hsin4
    have hsquare : (θ / 4) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
      (sq_le_sq₀ (by positivity) hs0).mpr hsin4
    have hb4 : b ≤ θ / 4 := by linarith [hθ.1]
    have hbsquare : b ^ 2 ≤ (θ / 4) ^ 2 :=
      (sq_le_sq₀ hb.le (by positivity)).mpr hb4
    have hbSin : b ^ 2 ≤ Real.sin (θ / 2) ^ 2 := hbsquare.trans hsquare
    have hnonpos : fp θ ≤ 0 := by
      rw [hphase]
      have h3 := mul_le_mul_of_nonneg_left hbSin ht0.le
      nlinarith [mul_nonneg ht0.le (sq_nonneg (Real.sin (θ / 2)))]
    rw [abs_of_nonpos hnonpos, hphase]
    have h1 := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ 4 * t by positivity)
    have h2 := mul_le_mul_of_nonneg_left hbsquare (show 0 ≤ t by positivity)
    nlinarith
  have hpnorm (θ : ℝ) (hθ : θ ∈ Set.uIcc (4 * b) (Real.pi / 2)) :
      (3 / 16 : ℝ) * t * θ ^ 2 ≤ ‖(fp θ : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hp θ hθ
  have hne (θ : ℝ) (hθ : θ ∈ Set.uIcc (4 * b) (Real.pi / 2)) : fp θ ≠ 0 := by
    have hlowpos : 0 < (3 / 16 : ℝ) * t * θ ^ 2 :=
      mul_pos (mul_pos (by norm_num) ht0) (sq_pos_of_pos (hθpos θ hθ))
    have hpos : 0 < |fp θ| := hlowpos.trans_le (hp θ hθ)
    exact abs_pos.mp hpos
  let U : ℝ → ℂ := fun θ => (Real.sin θ : ℂ) / (fp θ : ℂ)
  let V : ℝ → ℂ := fun θ => -Complex.I * Complex.exp ((f θ : ℂ) * Complex.I)
  let U' : ℝ → ℂ := fun θ =>
    ((Real.cos θ : ℂ) * (fp θ : ℂ) - (Real.sin θ : ℂ) * (fpp θ : ℂ)) / (fp θ : ℂ) ^ 2
  let V' : ℝ → ℂ := fun θ => (fp θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)
  let R : ℝ → ℝ := fun θ => (560 / (9 * t)) / θ ^ 2
  have hfcont : ContinuousOn f (Set.uIcc (4 * b) (Real.pi / 2)) :=
    HasDerivAt.continuousOn (fun θ _ => hf θ)
  have hfpcont : ContinuousOn fp (Set.uIcc (4 * b) (Real.pi / 2)) :=
    HasDerivAt.continuousOn (fun θ _ => hfp θ)
  have hU (θ : ℝ) (hθ : θ ∈ Set.uIcc (4 * b) (Real.pi / 2)) : HasDerivAt U (U' θ) θ := by
    have hd := (Real.hasDerivAt_sin θ).ofReal_comp.div (hfp θ).ofReal_comp
      (Complex.ofReal_ne_zero.mpr (hne θ hθ))
    convert! hd using 1
  have hV (θ : ℝ) (hθ : θ ∈ Set.uIcc (4 * b) (Real.pi / 2)) : HasDerivAt V (V' θ) θ := by
    have h := ((hf θ).ofReal_comp.mul_const Complex.I).cexp.const_mul (-Complex.I)
    have heq : -Complex.I *
        (Complex.exp ((f θ : ℂ) * Complex.I) * ((fp θ : ℂ) * Complex.I)) = V' θ := by
      dsimp [V']
      ring_nf
      simp
    rw [heq] at h
    simpa only [V] using h
  have hprod (θ : ℝ) (hθ : θ ∈ Set.uIcc (4 * b) (Real.pi / 2)) :
      U θ * V' θ = (Real.sin θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I) := by
    dsimp [U, V']
    rw [div_mul_eq_mul_div, ← mul_assoc]
    field_simp [Complex.ofReal_ne_zero.mpr (hne θ hθ)]
  have hUcont : ContinuousOn U (Set.uIcc (4 * b) (Real.pi / 2)) := by
    apply ContinuousOn.div (Complex.continuous_ofReal.comp_continuousOn Real.continuous_sin.continuousOn)
      (Complex.continuous_ofReal.comp_continuousOn hfpcont)
    intro θ hθ
    exact Complex.ofReal_ne_zero.mpr (hne θ hθ)
  have hVcont : ContinuousOn V (Set.uIcc (4 * b) (Real.pi / 2)) := by
    exact continuousOn_const.mul
      (((Complex.continuous_ofReal.comp_continuousOn hfcont).mul continuousOn_const).cexp)
  have hU'cont : ContinuousOn U' (Set.uIcc (4 * b) (Real.pi / 2)) := by
    apply ContinuousOn.div
    · exact ((Complex.continuous_ofReal.comp_continuousOn Real.continuous_cos.continuousOn).mul
        (Complex.continuous_ofReal.comp_continuousOn hfpcont)).sub
        ((Complex.continuous_ofReal.comp_continuousOn Real.continuous_sin.continuousOn).mul
          (Complex.continuous_ofReal.comp_continuousOn hfppcont.continuousOn))
    · exact (Complex.continuous_ofReal.comp_continuousOn hfpcont).pow 2
    · intro θ hθ
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hne θ hθ))
  have hV'cont : ContinuousOn V' (Set.uIcc (4 * b) (Real.pi / 2)) := by
    exact (Complex.continuous_ofReal.comp_continuousOn hfpcont).mul
      (((Complex.continuous_ofReal.comp_continuousOn hfcont).mul continuousOn_const).cexp)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hUcont hVcont
    (fun θ hθ => hU θ (by exact ⟨hθ.1.le, hθ.2.le⟩))
    (fun θ hθ => hV θ (by exact ⟨hθ.1.le, hθ.2.le⟩))
    hU'cont.intervalIntegrable hV'cont.intervalIntegrable
  have hform : (∫ θ in 4 * b..Real.pi / 2,
        (Real.sin θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)) =
      U (Real.pi / 2) * V (Real.pi / 2) - U (4 * b) * V (4 * b) -
        ∫ θ in 4 * b..Real.pi / 2, U' θ * V θ := by
    rw [← hibp]
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact (hprod θ hθ).symm
  have hboundary_left : ‖U (4 * b) * V (4 * b)‖ ≤ (4 / 3 : ℝ) * (1 / (t * b)) := by
    have hmem : 4 * b ∈ Set.uIcc (4 * b) (Real.pi / 2) := Set.left_mem_uIcc
    have hp' := hpnorm (4 * b) hmem
    have hs := Real.sin_le (show 0 ≤ 4 * b by positivity)
    calc
      ‖U (4 * b) * V (4 * b)‖ = Real.sin (4 * b) / ‖(fp (4 * b) : ℂ)‖ := by
        simp only [U, V, norm_mul, norm_div, norm_neg, Complex.norm_I,
          Complex.norm_exp_ofReal_mul_I, one_mul, mul_one, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_of_nonneg (hsin0 (4 * b) hmem)]
      _ ≤ (4 * b) / ‖(fp (4 * b) : ℂ)‖ :=
        div_le_div_of_nonneg_right hs (norm_nonneg _)
      _ ≤ (4 * b) / ((3 / 16 : ℝ) * t * (4 * b) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hp'
      _ = (4 / 3 : ℝ) * (1 / (t * b)) := by
        field_simp [ht0.ne', hb.ne']
        ring
  have hboundary_right : ‖U (Real.pi / 2) * V (Real.pi / 2)‖ ≤ 1 / (t * b) := by
    have hmem : Real.pi / 2 ∈ Set.uIcc (4 * b) (Real.pi / 2) := Set.right_mem_uIcc
    have hpc : t ≤ ‖(fp (Real.pi / 2) : ℂ)‖ := by
      simp only [fp, Real.cos_pi_div_two, mul_zero, zero_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_neg, abs_of_pos (ht0.trans hnt)]
      exact hnt.le
    calc
      ‖U (Real.pi / 2) * V (Real.pi / 2)‖ =
          Real.sin (Real.pi / 2) / ‖(fp (Real.pi / 2) : ℂ)‖ := by
        simp only [U, V, norm_mul, norm_div, norm_neg, Complex.norm_I,
          Complex.norm_exp_ofReal_mul_I, one_mul, mul_one, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_of_nonneg (hsin0 (Real.pi / 2) hmem)]
      _ ≤ 1 / ‖(fp (Real.pi / 2) : ℂ)‖ := by
        apply div_le_div_of_nonneg_right _ (norm_nonneg _)
        have hs1 := Real.abs_sin_le_one (Real.pi / 2)
        rwa [abs_of_nonneg (hsin0 _ hmem)] at hs1
      _ ≤ 1 / t := one_div_le_one_div_of_le ht0 hpc
      _ ≤ 1 / (t * b) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
  have hrem (θ : ℝ) (hθ : θ ∈ Set.uIcc (4 * b) (Real.pi / 2)) : ‖U' θ * V θ‖ ≤ R θ := by
    have hp' := hpnorm θ hθ
    have hlowpos : 0 < (3 / 16 : ℝ) * t * θ ^ 2 :=
      mul_pos (mul_pos (by norm_num) ht0) (sq_pos_of_pos (hθpos θ hθ))
    have hp0 : 0 < ‖(fp θ : ℂ)‖ := hlowpos.trans_le hp'
    have hs0 := hsin0 θ hθ
    have hθ0 := (hθpos θ hθ).le
    have hs := Real.sin_le hθ0
    have hnum : ‖(Real.cos θ : ℂ) * (fp θ : ℂ) - (Real.sin θ : ℂ) * (fpp θ : ℂ)‖ ≤
        ‖(fp θ : ℂ)‖ + 2 * t * θ ^ 2 := by
      calc
        ‖(Real.cos θ : ℂ) * (fp θ : ℂ) - (Real.sin θ : ℂ) * (fpp θ : ℂ)‖ ≤
            ‖(Real.cos θ : ℂ) * (fp θ : ℂ)‖ + ‖(Real.sin θ : ℂ) * (fpp θ : ℂ)‖ := norm_sub_le _ _
        _ = |Real.cos θ| * ‖(fp θ : ℂ)‖ + |Real.sin θ| * |fpp θ| := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 * ‖(fp θ : ℂ)‖ + θ * (2 * t * θ) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg _)
          · rw [abs_of_nonneg hs0]
            have hfpp0 : fpp θ ≤ 0 := by
              dsimp [fpp]
              exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hs0
            rw [abs_of_nonpos hfpp0]
            dsimp [fpp]
            have h1 := mul_le_mul_of_nonneg_left hs
              (show 0 ≤ 2 * t * Real.sin θ by positivity)
            have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * t * θ by positivity)
            nlinarith
        _ = ‖(fp θ : ℂ)‖ + 2 * t * θ ^ 2 := by ring
    have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg ‖(fp θ : ℂ)‖)
    have h1 : 1 / ‖(fp θ : ℂ)‖ ≤ (16 / 3 : ℝ) * (1 / (t * θ ^ 2)) := by
      calc
        1 / ‖(fp θ : ℂ)‖ ≤ 1 / ((3 / 16 : ℝ) * t * θ ^ 2) :=
          one_div_le_one_div_of_le hlowpos hp'
        _ = (16 / 3 : ℝ) * (1 / (t * θ ^ 2)) := by
          field_simp [ht0.ne', (hθpos θ hθ).ne']
    have hsq : ((3 / 16 : ℝ) * t * θ ^ 2) ^ 2 ≤ ‖(fp θ : ℂ)‖ ^ 2 :=
      (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hp'
    have h2 : (2 * t * θ ^ 2) / ‖(fp θ : ℂ)‖ ^ 2 ≤
        (512 / 9 : ℝ) * (1 / (t * θ ^ 2)) := by
      calc
        (2 * t * θ ^ 2) / ‖(fp θ : ℂ)‖ ^ 2 ≤
            (2 * t * θ ^ 2) / ((3 / 16 : ℝ) * t * θ ^ 2) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlowpos) hsq
        _ = (512 / 9 : ℝ) * (1 / (t * θ ^ 2)) := by
          field_simp [ht0.ne', (hθpos θ hθ).ne']
          norm_num
    calc
      ‖U' θ * V θ‖ = ‖(Real.cos θ : ℂ) * (fp θ : ℂ) - (Real.sin θ : ℂ) * (fpp θ : ℂ)‖ /
          ‖(fp θ : ℂ)‖ ^ 2 := by
        simp only [U', V, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_I,
          Complex.norm_exp_ofReal_mul_I, one_mul, mul_one]
      _ ≤ (‖(fp θ : ℂ)‖ + 2 * t * θ ^ 2) / ‖(fp θ : ℂ)‖ ^ 2 := hdiv
      _ = 1 / ‖(fp θ : ℂ)‖ + (2 * t * θ ^ 2) / ‖(fp θ : ℂ)‖ ^ 2 := by
        field_simp [hp0.ne']
      _ ≤ (16 / 3 : ℝ) * (1 / (t * θ ^ 2)) + (512 / 9 : ℝ) * (1 / (t * θ ^ 2)) :=
        add_le_add h1 h2
      _ = R θ := by dsimp [R]; ring
  have hinvcont : ContinuousOn (fun θ : ℝ => (θ ^ 2)⁻¹) (Set.uIcc (4 * b) (Real.pi / 2)) := by
    apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
    intro θ hθ
    exact pow_ne_zero 2 (hθne θ hθ)
  have hRcont : ContinuousOn R (Set.uIcc (4 * b) (Real.pi / 2)) := by
    exact continuousOn_const.mul hinvcont
  have hR : ‖∫ θ in 4 * b..Real.pi / 2, U' θ * V θ‖ ≤ ∫ θ in 4 * b..Real.pi / 2, R θ := by
    apply intervalIntegral.norm_integral_le_of_norm_le hab
    · filter_upwards [] with θ hθ
      apply hrem θ
      rw [Set.uIcc_of_le hab]
      exact ⟨hθ.1.le, hθ.2⟩
    · exact hRcont.intervalIntegrable
  have hderiv (θ : ℝ) (hθ : θ ∈ Set.uIcc (4 * b) (Real.pi / 2)) :
      HasDerivAt (fun y : ℝ => -y⁻¹) ((θ ^ 2)⁻¹) θ := by
    convert! ((hasDerivAt_id θ).inv (hθne θ hθ)).neg using 1
    dsimp only [id_eq]
    field_simp [hθne θ hθ]
  have hi : (∫ θ in 4 * b..Real.pi / 2, (θ ^ 2)⁻¹) =
      (4 * b)⁻¹ - (Real.pi / 2)⁻¹ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hinvcont.intervalIntegrable
    convert h using 1 <;> ring
  have hRbound : (∫ θ in 4 * b..Real.pi / 2, R θ) ≤ (140 / 9 : ℝ) * (1 / (t * b)) := by
    calc
      (∫ θ in 4 * b..Real.pi / 2, R θ) =
          (560 / (9 * t)) * ((4 * b)⁻¹ - (Real.pi / 2)⁻¹) := by
        dsimp [R]
        change (∫ θ in 4 * b..Real.pi / 2, (560 / (9 * t)) * (θ ^ 2)⁻¹) = _
        rw [intervalIntegral.integral_const_mul, hi]
      _ ≤ (560 / (9 * t)) * (4 * b)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [inv_nonneg.mpr (show 0 ≤ Real.pi / 2 by positivity)]
      _ = (140 / 9 : ℝ) * (1 / (t * b)) := by
        field_simp [ht0.ne', hb.ne']
        ring
  change ‖∫ θ in 4 * b..Real.pi / 2, (Real.sin θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤ _
  rw [hform]
  calc
    ‖U (Real.pi / 2) * V (Real.pi / 2) - U (4 * b) * V (4 * b) -
        ∫ θ in 4 * b..Real.pi / 2, U' θ * V θ‖ ≤
      ‖U (Real.pi / 2) * V (Real.pi / 2)‖ + ‖U (4 * b) * V (4 * b)‖ +
        ‖∫ θ in 4 * b..Real.pi / 2, U' θ * V θ‖ := by
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 1 / (t * b) + (4 / 3 : ℝ) * (1 / (t * b)) + (140 / 9 : ℝ) * (1 / (t * b)) :=
      add_le_add (add_le_add hboundary_right hboundary_left) (hR.trans hRbound)
    _ = (161 / 9 : ℝ) * (1 / (t * b)) := by ring

/-- Nonstationary right interval for the exact below-edge phase. -/
theorem norm_integral_sin_mul_cexp_right (n b t : ℝ) (hn : n = 2 * t - t * b ^ 2)
    (hb : 0 < b) (hbπ : b ≤ Real.pi / 8) (htb : 1 < t * b ^ 3) :
    ‖∫ θ in 4 * b..Real.pi / 2, (Real.sin θ : ℂ) *
      Complex.exp (((2 * t * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)‖ ≤
      (161 / 9 : ℝ) * (1 / (t * b)) := by
  have hb1 : b < 1 := by have hp := Real.pi_le_four; linarith
  have ht : 1 < t := by
    have hb3 : b ^ 3 ≤ 1 := by nlinarith [sq_nonneg b]
    by_contra! hn'
    have hm := mul_le_mul_of_nonneg_right hn' (show 0 ≤ b ^ 3 by positivity)
    nlinarith
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hb2lt : b ^ 2 < 1 := by nlinarith [sq_nonneg b]
  have hnt : t < n := by
    rw [hn]
    have hm := mul_pos ht0 (sub_pos.mpr hb2lt)
    nlinarith
  have hnd : 2 * t - n = t * b ^ 2 := by rw [hn]; ring
  exact norm_integral_sin_mul_cexp_right_of_le n b t hnt hnd.le hb hbπ ht

end LargestTypicalDegrees
