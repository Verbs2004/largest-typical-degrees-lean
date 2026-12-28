/-
Mixed positive-row/negative-column BOO resolvent identity.
-/
import BooMixedKDotL

set_option maxHeartbeats 1000000

noncomputable section

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory Finset

namespace LargestTypicalDegrees

/-- Product-rule derivative of one mixed-sign resolvent summand. -/
theorem hasDerivAt_mixed_K_mul_booL (a b k : ℕ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => booCorrelationSite y (a : ℤ) (k : ℤ) *
        booLSite y (k : ℤ) (Int.negSucc b))
      ((besselJ a (2 * t) * besselJ (k + 1) (2 * t) +
          besselJ (a + 1) (2 * t) * besselJ k (2 * t)) *
        booLSite t (k : ℤ) (Int.negSucc b) +
        booCorrelationSite t (a : ℤ) (k : ℤ) *
          (t ^ (k + b : ℕ) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ)))) t := by
  have hK := hasDerivAt_booCorrelationSite_ofNat_ofNat a k t
  have hL := hasDerivAt_booLSite_ofNat_negSucc b k t
  have h := hK.mul hL
  exact h

/-- A factorial norm bound for a mixed-sign `L` entry. -/
lemma norm_booLSite_ofNat_negSucc_le {R y : ℝ} (hy : |y| ≤ R) (hR : 0 ≤ R)
    (b k : ℕ) : ‖booLSite y (k : ℤ) (Int.negSucc b)‖ ≤
      R ^ (k + b + 1) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ)) := by
  rw [booLSite_skew, booLSite_negSucc_ofNat]
  simp only [norm_neg, norm_div, norm_mul, norm_pow, Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ (Nat.factorial k : ℝ) by positivity),
    abs_of_nonneg (show (0 : ℝ) ≤ (Nat.factorial b : ℝ) by positivity)]
  apply div_le_div₀ (pow_nonneg hR _) (pow_le_pow_left₀ (abs_nonneg _) hy _) (by positivity)
  rw [abs_of_nonneg (show (0 : ℝ) ≤ (b : ℝ) + k + 1 by positivity)]
  have hsum : (1 : ℝ) ≤ (b : ℝ) + k + 1 := by
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hP : 0 ≤ (Nat.factorial k : ℝ) * (Nat.factorial b : ℝ) := by positivity
  calc
    (Nat.factorial k : ℝ) * (Nat.factorial b : ℝ) =
        1 * ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ)) := by ring
    _ ≤ ((b : ℝ) + k + 1) *
        ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ)) :=
      mul_le_mul_of_nonneg_right hsum hP
    _ = ((b : ℝ) + k + 1) * (Nat.factorial b : ℝ) * (Nat.factorial k : ℝ) := by ring

/-- Summability of one mixed-sign resolvent series. -/
lemma summable_mixed_K_mul_booL (a b : ℕ) (t : ℝ) :
    Summable (fun k : ℕ => booCorrelationSite t (a : ℤ) (k : ℤ) *
      booLSite t (k : ℤ) (Int.negSucc b)) := by
  let R : ℝ := |t| + 1
  let B : ℕ → ℝ := fun k => R ^ (k + b + 1) /
    ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ))
  have hB : Summable B := by
    have h := (Real.summable_pow_div_factorial R).mul_left
      (R ^ (b + 1) / (Nat.factorial b : ℝ))
    apply h.congr
    intro k
    dsimp [B]
    ring
  apply Summable.of_norm_bounded hB
  intro k
  calc
    ‖booCorrelationSite t (a : ℤ) (k : ℤ) * booLSite t (k : ℤ) (Int.negSucc b)‖ ≤
        ‖booCorrelationSite t (a : ℤ) (k : ℤ)‖ *
          ‖booLSite t (k : ℤ) (Int.negSucc b)‖ := by rw [norm_mul]
    _ ≤ 1 * (R ^ (k + b + 1) /
        ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ))) := by
      have hK : ‖booCorrelationSite t (a : ℤ) (k : ℤ)‖ ≤ 1 := by
        rw [booCorrelationSite_ofNat_ofNat]
        exact norm_besselProjection_le_one (a : ℤ) (k : ℤ) t
      have hL : ‖booLSite t (k : ℤ) (Int.negSucc b)‖ ≤
          R ^ (k + b + 1) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ)) :=
        norm_booLSite_ofNat_negSucc_le (by dsimp [R]; linarith) (by dsimp [R]; positivity) b k
      exact mul_le_mul hK hL (norm_nonneg _) (by positivity)
    _ = B k := by dsimp [B]; ring

/-- Termwise derivative of the mixed-sign resolvent series. -/
theorem hasDerivAt_tsum_mixed_K_mul_booL (a b : ℕ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => ∑' k : ℕ, booCorrelationSite y (a : ℤ) (k : ℤ) *
        booLSite y (k : ℤ) (Int.negSucc b))
      (∑' k : ℕ, ((besselJ a (2 * t) * besselJ (k + 1) (2 * t) +
          besselJ (a + 1) (2 * t) * besselJ k (2 * t)) *
        booLSite t (k : ℤ) (Int.negSucc b) +
        booCorrelationSite t (a : ℤ) (k : ℤ) *
          (t ^ (k + b : ℕ) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ))))) t := by
  let R : ℝ := |t| + 1
  let C : ℝ := Real.exp R * Real.exp (R ^ 2)
  let u : ℕ → ℝ := fun k => ((2 * C ^ 2 + 1) * R ^ (b + 1) / (Nat.factorial b : ℝ)) *
    (R ^ k / (Nat.factorial k : ℝ))
  have hR : 1 ≤ R := by
    dsimp [R]
    have := abs_nonneg t
    linarith
  have hu : Summable u := (Real.summable_pow_div_factorial R).mul_left
    ((2 * C ^ 2 + 1) * R ^ (b + 1) / (Nat.factorial b : ℝ))
  have htR : |t| < R := by dsimp [R]; linarith
  have htmem : t ∈ Set.Ioo (-R) R := by
    exact ⟨by exact_mod_cast (neg_lt_of_abs_lt htR), by exact_mod_cast (lt_of_abs_lt htR)⟩
  apply hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => hasDerivAt_mixed_K_mul_booL a b k y)
    (fun k y hy => ?_) htmem (summable_mixed_K_mul_booL a b t) htmem
  have hyR : |y| ≤ R := (abs_lt.mpr hy).le
  have hJa := norm_besselJ_two_mul_le_exp_of_abs_le hyR a
  have hJa1 := norm_besselJ_two_mul_le_exp_of_abs_le hyR (a + 1)
  have hJk := norm_besselJ_two_mul_le_exp_of_abs_le hyR k
  have hJk1 := norm_besselJ_two_mul_le_exp_of_abs_le hyR (k + 1)
  have hdotK : ‖besselJ a (2 * y) * besselJ (k + 1) (2 * y) +
      besselJ (a + 1) (2 * y) * besselJ k (2 * y)‖ ≤ 2 * C ^ 2 := by
    calc
      ‖besselJ a (2 * y) * besselJ (k + 1) (2 * y) +
          besselJ (a + 1) (2 * y) * besselJ k (2 * y)‖ ≤
          ‖besselJ a (2 * y) * besselJ (k + 1) (2 * y)‖ +
            ‖besselJ (a + 1) (2 * y) * besselJ k (2 * y)‖ := norm_add_le _ _
      _ ≤ C ^ 2 + C ^ 2 := by
        rw [norm_mul, norm_mul]
        have h₁ : ‖besselJ a (2 * y)‖ * ‖besselJ (k + 1) (2 * y)‖ ≤ C ^ 2 := by
          nlinarith [norm_nonneg (besselJ a (2 * y)), norm_nonneg (besselJ (k + 1) (2 * y)),
            sq_nonneg C]
        have h₂ : ‖besselJ (a + 1) (2 * y)‖ * ‖besselJ k (2 * y)‖ ≤ C ^ 2 := by
          nlinarith [norm_nonneg (besselJ (a + 1) (2 * y)), norm_nonneg (besselJ k (2 * y)),
            sq_nonneg C]
        linarith
      _ = 2 * C ^ 2 := by ring
  have hK : ‖booCorrelationSite y (a : ℤ) (k : ℤ)‖ ≤ 1 := by
    rw [booCorrelationSite_ofNat_ofNat]
    exact norm_besselProjection_le_one (a : ℤ) (k : ℤ) y
  have hL : ‖booLSite y (k : ℤ) (Int.negSucc b)‖ ≤
      R ^ (k + b + 1) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ)) :=
    norm_booLSite_ofNat_negSucc_le hyR (le_trans zero_le_one hR) b k
  have hDotL : ‖y ^ (k + b) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ))‖ ≤
      R ^ (k + b + 1) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ)) := by
    simp only [norm_div, norm_mul, norm_pow, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ (Nat.factorial k : ℝ) by positivity),
      abs_of_nonneg (show (0 : ℝ) ≤ (Nat.factorial b : ℝ) by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      |y| ^ (k + b) ≤ R ^ (k + b) := pow_le_pow_left₀ (abs_nonneg _) hyR _
      _ ≤ R ^ (k + b + 1) := by
        rw [pow_succ]
        have hp : 0 ≤ R ^ (k + b) := by positivity
        nlinarith
  calc
    ‖(besselJ a (2 * y) * besselJ (k + 1) (2 * y) +
        besselJ (a + 1) (2 * y) * besselJ k (2 * y)) *
        booLSite y (k : ℤ) (Int.negSucc b) +
        booCorrelationSite y (a : ℤ) (k : ℤ) *
          (y ^ (k + b) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ)))‖ ≤
        ‖(besselJ a (2 * y) * besselJ (k + 1) (2 * y) +
          besselJ (a + 1) (2 * y) * besselJ k (2 * y)) *
          booLSite y (k : ℤ) (Int.negSucc b)‖ +
          ‖booCorrelationSite y (a : ℤ) (k : ℤ) *
            (y ^ (k + b) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ)))‖ :=
      norm_add_le _ _
    _ ≤ (2 * C ^ 2) * (R ^ (k + b + 1) /
        ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ))) +
        R ^ (k + b + 1) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ)) := by
      rw [norm_mul, norm_mul]
      have h₁ : ‖besselJ a (2 * y) * besselJ (k + 1) (2 * y) +
          besselJ (a + 1) (2 * y) * besselJ k (2 * y)‖ *
          ‖booLSite y (k : ℤ) (Int.negSucc b)‖ ≤
          (2 * C ^ 2) * (R ^ (k + b + 1) /
            ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ))) :=
        mul_le_mul hdotK hL (norm_nonneg _) (by positivity)
      have h₂ : ‖booCorrelationSite y (a : ℤ) (k : ℤ)‖ *
          ‖y ^ (k + b) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ))‖ ≤
          R ^ (k + b + 1) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ)) := by
        have hh := mul_le_mul hK hDotL (norm_nonneg _) (by positivity)
        simpa using hh
      exact add_le_add h₁ h₂
    _ = u k := by
      dsimp [u]
      rw [pow_add]
      ring

/-- The mixed-sign residual is identically zero. -/
noncomputable def booMixedResidual (a b : ℕ) (t : ℝ) : ℝ :=
  booCorrelationSite t (a : ℤ) (Int.negSucc b) +
    (∑' k : ℕ, booCorrelationSite t (a : ℤ) (k : ℤ) * booLSite t (k : ℤ) (Int.negSucc b)) -
    booLSite t (a : ℤ) (Int.negSucc b)

lemma booMixedResidual_zero (a b : ℕ) : booMixedResidual a b 0 = 0 := by
  simp [booMixedResidual, booCorrelationSite_zero, booLSite_zero]

theorem hasDerivAt_booMixedResidual (a b : ℕ) (t : ℝ) :
    HasDerivAt (booMixedResidual a b)
      ((besselJ a (2 * t) * besselJ b (2 * t) -
          besselJ (a + 1) (2 * t) * besselJ (b + 1) (2 * t)) +
        (∑' k : ℕ, ((besselJ a (2 * t) * besselJ (k + 1) (2 * t) +
            besselJ (a + 1) (2 * t) * besselJ k (2 * t)) *
          booLSite t (k : ℤ) (Int.negSucc b) +
          booCorrelationSite t (a : ℤ) (k : ℤ) *
            (t ^ (k + b : ℕ) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ))))) -
        t ^ (a + b) / ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ))) t := by
  have hK := hasDerivAt_booCorrelationSite_ofNat_negSucc a b t
  have hS := hasDerivAt_tsum_mixed_K_mul_booL a b t
  have hL := hasDerivAt_booLSite_ofNat_negSucc b a t
  exact (hK.add hS).sub hL

theorem hasDerivAt_booMixedResidual_zero_of_ne (a b : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (booMixedResidual a b) 0 t := by
  have h := hasDerivAt_booMixedResidual a b t
  have hf := summable_mixed_dotK_mul_booL a b t
  have hg := summable_mixed_K_mul_dotL a b t
  rw [hf.tsum_add hg, tsum_mixed_dotK_mul_booL a b ht, tsum_mixed_K_mul_dotL] at h
  convert h using 1 <;> field_simp <;> ring

theorem hasDerivAt_booMixedResidual_zero_zero (a b : ℕ) :
    HasDerivAt (booMixedResidual a b) 0 0 := by
  have h := hasDerivAt_booMixedResidual a b 0
  have hsum : (∑' k : ℕ, ((besselJ a (2 * (0 : ℝ)) * besselJ (k + 1) (2 * (0 : ℝ)) +
      besselJ (a + 1) (2 * (0 : ℝ)) * besselJ k (2 * (0 : ℝ))) *
      booLSite 0 (k : ℤ) (Int.negSucc b) +
      booCorrelationSite 0 (a : ℤ) (k : ℤ) *
        ((0 : ℝ) ^ (k + b) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ))))) = 0 := by
    have hterm (k : ℕ) : (besselJ a (2 * (0 : ℝ)) * besselJ (k + 1) (2 * (0 : ℝ)) +
        besselJ (a + 1) (2 * (0 : ℝ)) * besselJ k (2 * (0 : ℝ))) *
        booLSite 0 (k : ℤ) (Int.negSucc b) +
        booCorrelationSite 0 (a : ℤ) (k : ℤ) *
          ((0 : ℝ) ^ (k + b) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ))) = 0 := by
      simp [booLSite_zero, booCorrelationSite_zero]
    simp only [hterm, tsum_zero]
  rw [hsum] at h
  cases a <;> cases b <;> simp [besselJ_zero] at h ⊢ <;> exact h

/-- Mixed positive-row/negative-column resolvent residual vanishes. -/
theorem booMixedResidual_eq_zero (a b : ℕ) (t : ℝ) : booMixedResidual a b t = 0 := by
  have hdiff : Differentiable ℝ (booMixedResidual a b) := by
    intro y
    exact (hasDerivAt_booMixedResidual a b y).differentiableAt
  have hzero : ∀ y : ℝ, deriv (booMixedResidual a b) y = 0 := by
    intro y
    by_cases hy : y = 0
    · subst y
      exact (hasDerivAt_booMixedResidual_zero_zero a b).deriv
    · exact (hasDerivAt_booMixedResidual_zero_of_ne a b hy).deriv
  have hconst := is_const_of_deriv_eq_zero hdiff hzero t 0
  rw [booMixedResidual_zero] at hconst
  exact hconst

/-- **Mixed positive-row/negative-column BOO resolvent identity.** -/
theorem booCorrelation_add_mul_booL_sub_booL_ofNat_negSucc (a b : ℕ) (t : ℝ) :
    booCorrelationSite t (a : ℤ) (Int.negSucc b) +
        (∑' k : ℤ, booCorrelationSite t (a : ℤ) k * booLSite t k (Int.negSucc b)) -
        booLSite t (a : ℤ) (Int.negSucc b) = 0 := by
  have hsupport : Function.support
      (fun k : ℤ => booCorrelationSite t (a : ℤ) k * booLSite t k (Int.negSucc b)) ⊆
      Set.range Int.ofNat := by
    intro k hk
    cases k with
    | ofNat k => exact ⟨k, rfl⟩
    | negSucc k =>
      exfalso
      apply hk
      change booCorrelationSite t (a : ℤ) (Int.negSucc k) *
        booLSite t (Int.negSucc k) (Int.negSucc b) = 0
      rw [booLSite_negSucc_negSucc]
      simp
  have hreindex := Function.Injective.tsum_eq Int.ofNat_injective hsupport
  rw [← hreindex]
  exact booMixedResidual_eq_zero a b t

/-- Reflection of a pair of negative sites, including the diagonal. -/
lemma booCorrelationSite_negSucc_negSucc (a k : ℕ) (t : ℝ) :
    booCorrelationSite t (Int.negSucc a) (Int.negSucc k) =
      booCorrelationSite t (a : ℤ) (k : ℤ) := by
  by_cases h : a = k
  · subst k
    exact booCorrelationSite_negSucc_diag a t
  · exact (booCorrelationSite_reflection_negSucc_negSucc_of_ne h t).symm

/-- Mixed-sign BOO correlation entries change sign under reflection of one site. -/
lemma booCorrelationSite_negSucc_ofNat_eq_neg (a b : ℕ) (t : ℝ) :
    booCorrelationSite t (Int.negSucc a) (b : ℤ) =
      -booCorrelationSite t (a : ℤ) (Int.negSucc b) := by
  rw [booCorrelationSite_negSucc_ofNat, booCorrelationSite_ofNat_negSucc,
    besselProjection_negSucc_ofNat, besselProjection_ofNat_negSucc]
  have hsigna : (-1 : ℝ) ^ (a * 2) = 1 := by
    rw [show a * 2 = 2 * a by omega, pow_mul]
    norm_num
  have hsignb : (-1 : ℝ) ^ (b * 2) = 1 := by
    rw [show b * 2 = 2 * b by omega, pow_mul]
    norm_num
  field_simp
  ring_nf
  rw [hsigna, hsignb]

/-- Mixed-sign `L` entries change sign under reflection of both sites. -/
lemma booLSite_negSucc_ofNat_eq_neg (a b : ℕ) (t : ℝ) :
    booLSite t (Int.negSucc a) (b : ℤ) =
      -booLSite t (a : ℤ) (Int.negSucc b) := by
  rw [booLSite_negSucc_ofNat, booLSite_skew t (a : ℤ) (Int.negSucc b),
    booLSite_negSucc_ofNat]
  field_simp
  ring

/-- **Mixed negative-row/positive-column BOO resolvent identity.** -/
theorem booCorrelation_add_mul_booL_sub_booL_negSucc_ofNat (a b : ℕ) (t : ℝ) :
    booCorrelationSite t (Int.negSucc a) (b : ℤ) +
        (∑' k : ℤ, booCorrelationSite t (Int.negSucc a) k * booLSite t k (b : ℤ)) -
        booLSite t (Int.negSucc a) (b : ℤ) = 0 := by
  have hsupport : Function.support
      (fun k : ℤ => booCorrelationSite t (Int.negSucc a) k * booLSite t k (b : ℤ)) ⊆
      Set.range Int.negSucc := by
    intro k hk
    have hkneg : k < 0 := by
      by_contra! hk0
      apply hk
      change booCorrelationSite t (Int.negSucc a) k * booLSite t k (b : ℤ) = 0
      rw [booLSite_eq_zero_of_nonneg_ofNat hk0 b]
      simp
    obtain ⟨r, rfl⟩ := Int.eq_negSucc_of_lt_zero hkneg
    exact ⟨r, rfl⟩
  have hinj : Function.Injective Int.negSucc := by
    intro x y hxy
    exact Int.negSucc.inj hxy
  have hreindex := Function.Injective.tsum_eq hinj hsupport
  rw [← hreindex]
  have hterm (r : ℕ) :
      booCorrelationSite t (Int.negSucc a) (Int.negSucc r) *
        booLSite t (Int.negSucc r) (b : ℤ) =
      -(booCorrelationSite t (a : ℤ) (r : ℤ) *
        booLSite t (r : ℤ) (Int.negSucc b)) := by
    rw [booCorrelationSite_negSucc_negSucc, booLSite_negSucc_ofNat_eq_neg]
    ring
  simp_rw [hterm]
  rw [tsum_neg, booCorrelationSite_negSucc_ofNat_eq_neg,
    booLSite_negSucc_ofNat_eq_neg]
  have hres := booMixedResidual_eq_zero a b t
  dsimp [booMixedResidual] at hres
  linarith

end LargestTypicalDegrees
