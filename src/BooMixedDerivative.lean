/-
Derivative and summation formulas for mixed-sign BOO resolvent entries.
-/
import BesselShiftedLommel
import BooDiagonalResolvent

noncomputable section

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory Finset

namespace LargestTypicalDegrees

lemma booCorrelationSite_ofNat_ofNat (a k : ℕ) (t : ℝ) :
    booCorrelationSite t (a : ℤ) (k : ℤ) = besselProjection (a : ℤ) (k : ℤ) t := by
  by_cases h : a = k
  · subst k
    simp [booCorrelationSite]
  · exact booCorrelationSite_ofNat_ofNat_of_ne h t

/-- Derivative of a same-sign BOO correlation entry. -/
theorem hasDerivAt_booCorrelationSite_ofNat_ofNat (a k : ℕ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => booCorrelationSite y (a : ℤ) (k : ℤ))
      (besselJ a (2 * t) * besselJ (k + 1) (2 * t) +
        besselJ (a + 1) (2 * t) * besselJ k (2 * t)) t := by
  by_cases hak : a = k
  · subst k
    have h := hasDerivAt_besselProjection_natDiag a t
    have hfun : (fun y : ℝ => booCorrelationSite y (a : ℤ) (a : ℤ)) =
        (fun y : ℝ => besselProjection (a : ℤ) (a : ℤ) y) := by
      funext y
      simp [booCorrelationSite]
    rw [hfun]
    convert h using 1 <;> ring
  have hne : a ≠ k := hak
  let W : ℝ → ℝ := fun y =>
    besselJZ (a : ℤ) (2 * y) * besselJZ ((k : ℤ) + 1) (2 * y) -
      besselJZ ((a : ℤ) + 1) (2 * y) * besselJZ (k : ℤ) (2 * y)
  let W' : ℝ → ℝ := fun y =>
    (besselJZ ((a : ℤ) - 1) (2 * y) - besselJZ ((a : ℤ) + 1) (2 * y)) *
        besselJZ ((k : ℤ) + 1) (2 * y) +
      besselJZ (a : ℤ) (2 * y) *
        (besselJZ (k : ℤ) (2 * y) - besselJZ ((k : ℤ) + 2) (2 * y)) -
      ((besselJZ (a : ℤ) (2 * y) - besselJZ ((a : ℤ) + 2) (2 * y)) *
        besselJZ (k : ℤ) (2 * y) +
      besselJZ ((a : ℤ) + 1) (2 * y) *
        (besselJZ ((k : ℤ) - 1) (2 * y) - besselJZ ((k : ℤ) + 1) (2 * y)))
  have hJa := hasDerivAt_besselJZ_two_mul (a : ℤ) t
  have hJk := hasDerivAt_besselJZ_two_mul (k : ℤ) t
  have hJa1 := hasDerivAt_besselJZ_two_mul ((a : ℤ) + 1) t
  have hJk1 := hasDerivAt_besselJZ_two_mul ((k : ℤ) + 1) t
  have hfun : (fun y : ℝ => booCorrelationSite y (a : ℤ) (k : ℤ)) =
      (fun y : ℝ => y * W y / ((a : ℝ) - k)) := by
    funext y
    rw [booCorrelationSite_ofNat_ofNat_of_ne hne, besselProjection_eq_offDiag]
    · rfl
    · exact_mod_cast hne
  rw [hfun]
  have h := (hasDerivAt_id t).mul ((hJa.mul hJk1).sub (hJa1.mul hJk)) |>.div_const
    ((a : ℝ) - k)
  have hakR0 : (a : ℝ) ≠ (k : ℝ) := by exact_mod_cast hne
  have hakR : (a : ℝ) - k ≠ 0 := sub_ne_zero.mpr hakR0
  have hpoly : 1 * W t + t * W' t =
      (besselJ a (2 * t) * besselJ (k + 1) (2 * t) +
        besselJ (a + 1) (2 * t) * besselJ k (2 * t)) * ((a : ℝ) - k) := by
    have ha := besselJZ_threeTermRecurrence (2 * t) (a : ℤ)
    have hk := besselJZ_threeTermRecurrence (2 * t) (k : ℤ)
    have ha1 := besselJZ_threeTermRecurrence (2 * t) ((a : ℤ) + 1)
    have hk1 := besselJZ_threeTermRecurrence (2 * t) ((k : ℤ) + 1)
    have ha1c : (a : ℤ) + 1 - 1 = (a : ℤ) := by ring
    have hk1c : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
    have ha2c : (a : ℤ) + 1 + 1 = (a : ℤ) + 2 := by ring
    have hk2c : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
    rw [ha1c, ha2c] at ha1
    rw [hk1c, hk2c] at hk1
    dsimp [W, W']
    simp only [besselJZ_natCast', besselJZ_natCast_add_one', Int.cast_natCast,
      Int.cast_add, Int.cast_one] at ha hk ha1 hk1 ⊢
    have haJ : besselJ a (2 * t) = besselJZ (a : ℤ) (2 * t) := rfl
    have hkJ : besselJ k (2 * t) = besselJZ (k : ℤ) (2 * t) := rfl
    have ha1J : besselJ (a + 1) (2 * t) = besselJZ ((a : ℤ) + 1) (2 * t) := rfl
    have hk1J : besselJ (k + 1) (2 * t) = besselJZ ((k : ℤ) + 1) (2 * t) := rfl
    have ha2J : besselJ (a + 2) (2 * t) = besselJZ ((a : ℤ) + 2) (2 * t) := rfl
    have hk2J : besselJ (k + 2) (2 * t) = besselJZ ((k : ℤ) + 2) (2 * t) := rfl
    simp only [haJ, hkJ, ha1J, hk1J, ha2J, hk2J] at ha hk ha1 hk1 ⊢
    linear_combination
      (besselJZ ((a : ℤ) + 1) (2 * t) * hk + besselJZ (a : ℤ) (2 * t) * hk1 -
        besselJZ (k : ℤ) (2 * t) * ha1 - besselJZ ((k : ℤ) + 1) (2 * t) * ha) / 2
  have ha1c : (a : ℤ) + 1 - 1 = (a : ℤ) := by ring
  have hk1c : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
  have ha2c : (a : ℤ) + 1 + 1 = (a : ℤ) + 2 := by ring
  have hk2c : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
  refine h.congr_deriv ?_
  apply (div_eq_iff hakR).2
  simpa only [W, W', id_eq, Pi.mul_apply, Pi.sub_apply, Pi.add_apply,
    besselJZ_natCast', besselJZ_natCast_add_one', add_sub_cancel_right,
    ha1c, hk1c, ha2c, hk2c] using hpoly

/-- Derivative of the positive-to-negative BOO `L` entry. -/
theorem hasDerivAt_booLSite_ofNat_negSucc (b k : ℕ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => booLSite y (k : ℤ) (Int.negSucc b))
      (t ^ (k + b) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ))) t := by
  let D : ℝ := ((k : ℝ) + b + 1) * (Nat.factorial k : ℝ) * (Nat.factorial b : ℝ)
  have hfun : (fun y : ℝ => booLSite y (k : ℤ) (Int.negSucc b)) =
      (fun y : ℝ => y ^ (k + b + 1) / D) := by
    funext y
    rw [booLSite_skew, booLSite_negSucc_ofNat]
    dsimp [D]
    ring
  rw [hfun]
  have h := (hasDerivAt_pow (k + b + 1) t).div_const D
  have hD : D ≠ 0 := by dsimp [D]; positivity
  refine h.congr_deriv ?_
  dsimp [D]
  field_simp
  push_cast
  ring

/-- Every Bessel projection entry has norm at most one. -/
lemma norm_besselProjection_le_one (i j : ℤ) (t : ℝ) :
    ‖besselProjection i j t‖ ≤ 1 := by
  have hsquare : (besselProjection i j t) ^ 2 ≤ besselProjection i i t := by
    calc
      (besselProjection i j t) ^ 2 ≤ ∑' r : ℤ, (besselProjection i r t) ^ 2 :=
        (summable_besselProjection_sq i t).le_tsum j (fun r _ => sq_nonneg _)
      _ = besselProjection i i t := (besselProjection_diag_eq_tsum_sq i t).symm
  have hs : (besselProjection i j t) ^ 2 ≤ 1 := hsquare.trans (besselProjection_diag_le_one i t)
  have hb : -1 ≤ besselProjection i j t ∧ besselProjection i j t ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (besselProjection i j t)]
  simpa only [Real.norm_eq_abs] using (abs_le.mpr hb)

/-- Summability of the derivative-of-`K` times `L` mixed-sign series. -/
lemma summable_mixed_dotK_mul_booL (a b : ℕ) (t : ℝ) :
    Summable (fun k : ℕ => (besselJ a (2 * t) * besselJ (k + 1) (2 * t) +
      besselJ (a + 1) (2 * t) * besselJ k (2 * t)) *
      booLSite t (k : ℤ) (Int.negSucc b)) := by
  let C : ℝ := t ^ (b + 1) / (Nat.factorial b : ℝ)
  have hterm (k : ℕ) : (besselJ a (2 * t) * besselJ (k + 1) (2 * t) +
      besselJ (a + 1) (2 * t) * besselJ k (2 * t)) *
      booLSite t (k : ℤ) (Int.negSucc b) =
    C * (besselJ a (2 * t) * (lommelWeight (b + 1) t k * besselJ (k + 1) (2 * t)) +
      besselJ (a + 1) (2 * t) * (lommelWeight (b + 1) t k * besselJ k (2 * t))) := by
    rw [booLSite_skew, booLSite_negSucc_ofNat]
    dsimp [C, lommelWeight]
    field_simp
    push_cast
    ring
  have h₁ := (summable_lommelWeight_mul_besselJ (b + 1) (Nat.succ_pos b) t 1).mul_left
    (besselJ a (2 * t))
  have h₂ : Summable (fun k : ℕ => besselJ (a + 1) (2 * t) *
      (lommelWeight (b + 1) t k * besselJ k (2 * t))) := by
    simpa using (summable_lommelWeight_mul_besselJ (b + 1) (Nat.succ_pos b) t 0).mul_left
      (besselJ (a + 1) (2 * t))
  have hsum := (h₁.add h₂).mul_left C
  apply hsum.congr
  intro k
  exact (hterm k).symm

/-- Evaluation of the derivative-of-`K` times `L` mixed-sign sum. -/
theorem tsum_mixed_dotK_mul_booL (a b : ℕ) {t : ℝ} (ht : t ≠ 0) :
    (∑' k : ℕ, (besselJ a (2 * t) * besselJ (k + 1) (2 * t) +
        besselJ (a + 1) (2 * t) * besselJ k (2 * t)) *
        booLSite t (k : ℤ) (Int.negSucc b)) =
      t ^ b / (Nat.factorial b : ℝ) * besselJ a (2 * t) -
        besselJ a (2 * t) * besselJ b (2 * t) +
        besselJ (a + 1) (2 * t) * besselJ (b + 1) (2 * t) := by
  let C : ℝ := t ^ (b + 1) / (Nat.factorial b : ℝ)
  have hterm (k : ℕ) : (besselJ a (2 * t) * besselJ (k + 1) (2 * t) +
        besselJ (a + 1) (2 * t) * besselJ k (2 * t)) *
        booLSite t (k : ℤ) (Int.negSucc b) =
      C * (besselJ a (2 * t) * (lommelWeight (b + 1) t k * besselJ (k + 1) (2 * t)) +
        besselJ (a + 1) (2 * t) * (lommelWeight (b + 1) t k * besselJ k (2 * t))) := by
    rw [booLSite_skew, booLSite_negSucc_ofNat]
    dsimp [C, lommelWeight]
    field_simp
    push_cast
    ring
  simp_rw [hterm]
  have h₁ := hasSum_lommelSecond (b + 1) (Nat.succ_pos b) t ht
  have h₂ := hasSum_lommelFirst (b + 1) (Nat.succ_pos b) t ht
  have hsum := ((h₁.mul_left (besselJ a (2 * t))).add
    (h₂.mul_left (besselJ (a + 1) (2 * t)))).mul_left C
  rw [hsum.tsum_eq]
  dsimp [C]
  have hb : (Nat.factorial b : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end LargestTypicalDegrees
