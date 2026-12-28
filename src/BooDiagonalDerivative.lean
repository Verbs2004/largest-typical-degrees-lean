/-
Derivatives needed to extend the BOO resolvent identity to diagonal entries.
-/
import BesselPrimeRecurrence
import BooResolvent

noncomputable section

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Derivative of a mixed-sign BOO correlation entry in factored form. -/
theorem hasDerivAt_booCorrelationSite_ofNat_negSucc (i r : ℕ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => booCorrelationSite y (i : ℤ) (Int.negSucc r))
      (besselJ i (2 * t) * besselJ r (2 * t) -
        besselJ (i + 1) (2 * t) * besselJ (r + 1) (2 * t)) t := by
  let W : ℝ → ℝ := fun y =>
    besselJZ (i : ℤ) (2 * y) * besselJZ (r : ℤ) (2 * y) +
      besselJZ ((i : ℤ) + 1) (2 * y) * besselJZ ((r : ℤ) + 1) (2 * y)
  let W' : ℝ → ℝ := fun y =>
    (besselJZ ((i : ℤ) - 1) (2 * y) - besselJZ ((i : ℤ) + 1) (2 * y)) *
        besselJZ (r : ℤ) (2 * y) +
      besselJZ (i : ℤ) (2 * y) *
        (besselJZ ((r : ℤ) - 1) (2 * y) - besselJZ ((r : ℤ) + 1) (2 * y)) +
      (besselJZ (i : ℤ) (2 * y) - besselJZ ((i : ℤ) + 2) (2 * y)) *
        besselJZ ((r : ℤ) + 1) (2 * y) +
      besselJZ ((i : ℤ) + 1) (2 * y) *
        (besselJZ (r : ℤ) (2 * y) - besselJZ ((r : ℤ) + 2) (2 * y))
  have hJi := hasDerivAt_besselJZ_two_mul (i : ℤ) t
  have hJr := hasDerivAt_besselJZ_two_mul (r : ℤ) t
  have hJi1 := hasDerivAt_besselJZ_two_mul ((i : ℤ) + 1) t
  have hJr1 := hasDerivAt_besselJZ_two_mul ((r : ℤ) + 1) t
  have hfun : (fun y : ℝ => booCorrelationSite y (i : ℤ) (Int.negSucc r)) =
      (fun y : ℝ => y * W y / ((i : ℝ) + r + 1)) := by
    funext y
    rw [booCorrelationSite_ofNat_negSucc, besselProjection_ofNat_negSucc]
    have hsign : (-1 : ℝ) ^ (r * 2) = 1 := by
      rw [show r * 2 = 2 * r by omega, pow_mul]
      norm_num
    dsimp [W]
    simp only [besselJZ_natCast', besselJZ_natCast_add_one']
    ring_nf
    rw [hsign]
    ring
  rw [hfun]
  have h := (hasDerivAt_id t).mul ((hJi.mul hJr).add (hJi1.mul hJr1)) |>.div_const
    ((i : ℝ) + r + 1)
  have ha : (i : ℝ) + r + 1 ≠ 0 := by positivity
  refine h.congr_deriv ?_
  apply (div_eq_iff ha).2
  have hi := besselJZ_threeTermRecurrence (2 * t) (i : ℤ)
  have hr := besselJZ_threeTermRecurrence (2 * t) (r : ℤ)
  have hi1 := besselJZ_threeTermRecurrence (2 * t) ((i : ℤ) + 1)
  have hr1 := besselJZ_threeTermRecurrence (2 * t) ((r : ℤ) + 1)
  dsimp [W, W']
  have hi1cast : (i : ℤ) + 1 - 1 = (i : ℤ) := by ring
  have hr1cast : (r : ℤ) + 1 - 1 = (r : ℤ) := by ring
  have hi2cast : (i : ℤ) + 1 + 1 = (i : ℤ) + 2 := by ring
  have hr2cast : (r : ℤ) + 1 + 1 = (r : ℤ) + 2 := by ring
  rw [hi1cast, hi2cast] at hi1
  rw [hr1cast, hr2cast] at hr1
  rw [hi1cast, hi2cast, hr1cast, hr2cast]
  have hiJ : besselJ i (2 * t) = besselJZ (i : ℤ) (2 * t) := rfl
  have hrJ : besselJ r (2 * t) = besselJZ (r : ℤ) (2 * t) := rfl
  have hi1J : besselJ (i + 1) (2 * t) = besselJZ ((i : ℤ) + 1) (2 * t) := rfl
  have hr1J : besselJ (r + 1) (2 * t) = besselJZ ((r : ℤ) + 1) (2 * t) := rfl
  rw [hiJ, hrJ, hi1J, hr1J]
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_one] at hi hr hi1 hr1 ⊢
  linear_combination
    (besselJZ ((r : ℤ) + 1) (2 * t) * hi1 +
      besselJZ ((i : ℤ) + 1) (2 * t) * hr1 -
      besselJZ (r : ℤ) (2 * t) * hi - besselJZ (i : ℤ) (2 * t) * hr) / 2

/-- Derivative of the negative-to-positive BOO `L` entry. -/
theorem hasDerivAt_booLSite_negSucc_ofNat (i r : ℕ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => booLSite y (Int.negSucc r) (i : ℤ))
      (-t ^ (i + r) / ((Nat.factorial r : ℝ) * (Nat.factorial i : ℝ))) t := by
  let D : ℝ := ((i : ℝ) + r + 1) * (Nat.factorial r : ℝ) * (Nat.factorial i : ℝ)
  have hfun : (fun y : ℝ => booLSite y (Int.negSucc r) (i : ℤ)) =
      (fun y : ℝ => -y ^ (i + r + 1) / D) := by
    funext y
    rw [booLSite_negSucc_ofNat]
    dsimp [D]
    ring
  rw [hfun]
  have h := (hasDerivAt_pow (i + r + 1) t).neg.div_const D
  have hD : D ≠ 0 := by dsimp [D]; positivity
  refine h.congr_deriv ?_
  dsimp [D]
  field_simp
  push_cast
  ring

/-- Product-rule derivative of one negative-site resolvent summand. -/
theorem hasDerivAt_booNegativeResolventTerm (i r : ℕ) (t : ℝ) :
    HasDerivAt (booNegativeResolventTerm · i i r)
      (-2 * t ^ (i + r + 1) /
        (((i : ℝ) + r + 1) * (Nat.factorial r : ℝ) * (Nat.factorial i : ℝ)) *
        (besselJ i (2 * t) * besselJ r (2 * t))) t := by
  have hK := hasDerivAt_booCorrelationSite_ofNat_negSucc i r t
  have hL := hasDerivAt_booLSite_negSucc_ofNat i r t
  have hfun : (booNegativeResolventTerm · i i r) =
      (fun y : ℝ => booCorrelationSite y (i : ℤ) (Int.negSucc r) *
        booLSite y (Int.negSucc r) (i : ℤ)) := by
    funext y
    rw [booNegativeResolventTerm, booCorrelationSite_ofNat_negSucc]
  rw [hfun]
  have h := hK.mul hL
  refine h.congr_deriv ?_
  rw [booCorrelationSite_ofNat_negSucc, besselProjection_ofNat_negSucc,
    booLSite_negSucc_ofNat]
  have hsign : (-1 : ℝ) ^ (r * 2) = 1 := by
    rw [show r * 2 = 2 * r by omega, pow_mul]
    norm_num
  field_simp
  ring_nf
  rw [hsign]
  ring


/-- Absolute summability of the diagonal factorial-weighted resolvent terms. -/
lemma summable_booPositiveLommelTerm_diag (i : ℕ) (t : ℝ) :
    Summable (booPositiveLommelTerm t i i) := by
  let A : ℕ → ℝ := fun r =>
    |besselJ i (2 * t)| * ‖lommelWeight (i + 1) t r * besselJ r (2 * t)‖ +
      |besselJ (i + 1) (2 * t)| * ‖lommelWeight (i + 1) t r * besselJ (r + 1) (2 * t)‖
  have hA : Summable A :=
    ((summable_norm_lommelWeight_mul_besselJ (i + 1) (Nat.succ_pos i) t 0).mul_left
      |besselJ i (2 * t)|).add
    ((summable_norm_lommelWeight_mul_besselJ (i + 1) (Nat.succ_pos i) t 1).mul_left
      |besselJ (i + 1) (2 * t)|)
  apply Summable.of_norm_bounded hA
  intro r
  have ha : (1 : ℝ) ≤ (r : ℝ) + i + 1 := by
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  have ha0 : (0 : ℝ) < ‖(r : ℝ) + i + 1‖ :=
    norm_pos_iff.mpr (by positivity)
  have hrewrite : booPositiveLommelTerm t i i r =
      lommelWeight (i + 1) t r *
        (besselJ i (2 * t) * besselJ r (2 * t) +
          besselJ (i + 1) (2 * t) * besselJ (r + 1) (2 * t)) /
        ((r : ℝ) + i + 1) := by
    dsimp [booPositiveLommelTerm, lommelWeight]
    field_simp
    push_cast
    ring
  rw [hrewrite]
  simp only [norm_div]
  calc
    ‖lommelWeight (i + 1) t r *
        (besselJ i (2 * t) * besselJ r (2 * t) +
          besselJ (i + 1) (2 * t) * besselJ (r + 1) (2 * t))‖ /
        ‖(r : ℝ) + i + 1‖ ≤
      ‖lommelWeight (i + 1) t r *
        (besselJ i (2 * t) * besselJ r (2 * t) +
          besselJ (i + 1) (2 * t) * besselJ (r + 1) (2 * t))‖ := by
      apply (div_le_iff₀ ha0).2
      have hnonneg : 0 ≤ ‖lommelWeight (i + 1) t r *
        (besselJ i (2 * t) * besselJ r (2 * t) +
          besselJ (i + 1) (2 * t) * besselJ (r + 1) (2 * t))‖ := norm_nonneg _
      simpa only [Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) + i + 1 by positivity)] using
        (show ‖lommelWeight (i + 1) t r *
          (besselJ i (2 * t) * besselJ r (2 * t) +
            besselJ (i + 1) (2 * t) * besselJ (r + 1) (2 * t))‖ ≤
          ‖lommelWeight (i + 1) t r *
            (besselJ i (2 * t) * besselJ r (2 * t) +
              besselJ (i + 1) (2 * t) * besselJ (r + 1) (2 * t))‖ *
            ((r : ℝ) + i + 1) by nlinarith)
    _ ≤ ‖lommelWeight (i + 1) t r * besselJ i (2 * t) * besselJ r (2 * t)‖ +
        ‖lommelWeight (i + 1) t r * besselJ (i + 1) (2 * t) * besselJ (r + 1) (2 * t)‖ := by
      simpa only [mul_add, mul_assoc] using
        (norm_add_le
          (lommelWeight (i + 1) t r * besselJ i (2 * t) * besselJ r (2 * t))
          (lommelWeight (i + 1) t r * besselJ (i + 1) (2 * t) * besselJ (r + 1) (2 * t)))
    _ = A r := by
      dsimp [A]
      simp only [Real.norm_eq_abs, abs_mul]
      ring

lemma summable_booNegativeResolventTerm (i : ℕ) (t : ℝ) :
    Summable (booNegativeResolventTerm t i i) := by
  have h := (summable_booPositiveLommelTerm_diag i t).mul_left
    (-(t ^ (i + 2) / (Nat.factorial i : ℝ)))
  apply h.congr
  intro r
  rw [booNegativeResolventTerm_eq]


/-- A uniform Bessel bound on a bounded real interval. -/
lemma norm_besselJ_two_mul_le_exp_of_abs_le {R y : ℝ} (hy : |y| ≤ R) (n : ℕ) :
    ‖besselJ n (2 * y)‖ ≤ Real.exp R * Real.exp (R ^ 2) := by
  calc
    ‖besselJ n (2 * y)‖ ≤ Real.exp (‖2 * y‖ / 2) * Real.exp ((‖2 * y‖ / 2) ^ 2) :=
      norm_besselJZ_le_exp (n : ℤ) (2 * y)
    _ = Real.exp |y| * Real.exp (|y| ^ 2) := by
      rw [norm_mul]
      norm_num
    _ ≤ Real.exp R * Real.exp (R ^ 2) := by
      have hy2 : |y| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
      gcongr <;> exact Real.exp_le_exp.mpr (by assumption)

/-- Termwise derivative of the diagonal negative-site resolvent series. -/
theorem hasDerivAt_tsum_booNegativeResolventTerm (i : ℕ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => ∑' r : ℕ, booNegativeResolventTerm y i i r)
      (∑' r : ℕ, -2 * t ^ (i + r + 1) /
        (((i : ℝ) + r + 1) * (Nat.factorial r : ℝ) * (Nat.factorial i : ℝ)) *
        (besselJ i (2 * t) * besselJ r (2 * t))) t := by
  let R : ℝ := |t| + 1
  let C : ℝ := Real.exp R * Real.exp (R ^ 2)
  let u : ℕ → ℝ := fun r =>
    (2 * C ^ 2 * R ^ (i + 1) / (Nat.factorial i : ℝ)) *
      (R ^ r / (Nat.factorial r : ℝ))
  have hR : 1 ≤ R := by
    dsimp [R]
    have := abs_nonneg t
    linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hu : Summable u := by
    exact (Real.summable_pow_div_factorial R).mul_left
      (2 * C ^ 2 * R ^ (i + 1) / (Nat.factorial i : ℝ))
  have htR : |t| < R := by dsimp [R]; linarith
  have htmem : t ∈ Set.Ioo (-R) R := by
    exact ⟨by exact_mod_cast (neg_lt_of_abs_lt htR), by exact_mod_cast (lt_of_abs_lt htR)⟩
  apply hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun r y _ => hasDerivAt_booNegativeResolventTerm i r y)
    (fun r y hy => ?_) htmem (summable_booNegativeResolventTerm i t) htmem
  have hyR : |y| ≤ R := by
    have hy' := abs_lt.mpr hy
    exact hy'.le
  have hJi : ‖besselJ i (2 * y)‖ ≤ C := norm_besselJ_two_mul_le_exp_of_abs_le hyR i
  have hJr : ‖besselJ r (2 * y)‖ ≤ C := norm_besselJ_two_mul_le_exp_of_abs_le hyR r
  have hprod : ‖besselJ i (2 * y) * besselJ r (2 * y)‖ ≤ C ^ 2 := by
    rw [norm_mul]
    nlinarith [norm_nonneg (besselJ i (2 * y)), norm_nonneg (besselJ r (2 * y)),
      sq_nonneg C]
  have ha : (1 : ℝ) ≤ (i : ℝ) + r + 1 := by
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  have hpow : |y| ^ (i + r + 1) ≤ R ^ (i + r + 1) :=
    pow_le_pow_left₀ (abs_nonneg _) hyR _
  have hfrac : |y| ^ (i + r + 1) /
      (((i : ℝ) + r + 1) * (Nat.factorial r : ℝ) * (Nat.factorial i : ℝ)) ≤
      R ^ (i + r + 1) / ((Nat.factorial r : ℝ) * (Nat.factorial i : ℝ)) :=
    div_le_div₀ (pow_nonneg (le_trans zero_le_one hR) _) hpow (by positivity) (by
      have hf : (0 : ℝ) ≤ (Nat.factorial r : ℝ) * (Nat.factorial i : ℝ) := by positivity
      nlinarith)
  have hleft : 2 * (|y| ^ (i + r + 1) /
      (((i : ℝ) + r + 1) * (Nat.factorial r : ℝ) * (Nat.factorial i : ℝ))) *
      ‖besselJ i (2 * y) * besselJ r (2 * y)‖ ≤
      2 * (R ^ (i + r + 1) /
        ((Nat.factorial r : ℝ) * (Nat.factorial i : ℝ))) * C ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by norm_num)) hprod
      (norm_nonneg _) (by positivity)
  calc
    ‖-2 * y ^ (i + r + 1) /
        (((i : ℝ) + r + 1) * (Nat.factorial r : ℝ) * (Nat.factorial i : ℝ)) *
        (besselJ i (2 * y) * besselJ r (2 * y))‖ =
        2 * (|y| ^ (i + r + 1) /
          (((i : ℝ) + r + 1) * (Nat.factorial r : ℝ) * (Nat.factorial i : ℝ))) *
          ‖besselJ i (2 * y) * besselJ r (2 * y)‖ := by
      simp only [norm_mul, norm_div, norm_neg, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (show (0 : ℝ) ≤ (Nat.factorial r : ℝ) by positivity),
        abs_of_nonneg (show (0 : ℝ) ≤ (Nat.factorial i : ℝ) by positivity),
        abs_of_nonneg (show (0 : ℝ) ≤ (i : ℝ) + r + 1 by positivity)]
      norm_num
      left
      ring
    _ ≤ _ := hleft
    _ = u r := by
      dsimp [u]
      rw [show i + r + 1 = (i + 1) + r by omega, pow_add]
      ring

/-- Evaluation of the derivative of the diagonal resolvent series. -/
theorem tsum_deriv_booNegativeResolventTerm (i : ℕ) {t : ℝ} (ht : t ≠ 0) :
    (∑' r : ℕ, -2 * t ^ (i + r + 1) /
      (((i : ℝ) + r + 1) * (Nat.factorial r : ℝ) * (Nat.factorial i : ℝ)) *
      (besselJ i (2 * t) * besselJ r (2 * t))) =
      -2 * besselJ i (2 * t) * besselJ (i + 1) (2 * t) := by
  let C : ℝ := -2 * besselJ i (2 * t) * t ^ (i + 1) / (Nat.factorial i : ℝ)
  have hterm (r : ℕ) :
      -2 * t ^ (i + r + 1) /
        (((i : ℝ) + r + 1) * (Nat.factorial r : ℝ) * (Nat.factorial i : ℝ)) *
        (besselJ i (2 * t) * besselJ r (2 * t)) =
        C * (lommelWeight (i + 1) t r * besselJ r (2 * t)) := by
    dsimp [C, lommelWeight]
    rw [show i + r + 1 = (i + 1) + r by omega, pow_add]
    field_simp
    push_cast
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_lommelFirst (i + 1) (Nat.succ_pos i) t ht]
  dsimp [C]
  have hfact : (Nat.factorial i : ℝ) ≠ 0 := by positivity
  field_simp

end LargestTypicalDegrees
