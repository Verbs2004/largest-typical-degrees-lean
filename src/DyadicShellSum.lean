/-
Base-four dyadic shell sums with square-root weights.
-/
import Mathlib

open scoped BigOperators Topology Real
open Finset Filter

namespace LargestTypicalDegrees.PoissonMean

/-- Weight of the base-four shell `r = 4^ℓ`, with `s = min h (4r)`. -/
noncomputable def dyadicShellWeight (h : ℕ) (ℓ : ℕ) : ℝ :=
  Real.sqrt (min (h : ℝ) (4 * (4 : ℝ) ^ ℓ) / (4 : ℝ) ^ ℓ)

lemma dyadicShellWeight_le_two_of_pow_le {h : ℕ} (hh : 1 ≤ h) {ℓ : ℕ}
    (hℓ : (4 : ℝ) ^ ℓ ≤ (h : ℝ)) :
    dyadicShellWeight h ℓ ≤ 2 := by
  have hr : 0 < (4 : ℝ) ^ ℓ := by positivity
  unfold dyadicShellWeight
  apply (Real.sqrt_le_iff).2
  constructor
  · norm_num
  · have hm : min (h : ℝ) (4 * (4 : ℝ) ^ ℓ) ≤ 4 * (4 : ℝ) ^ ℓ :=
      min_le_right _ _
    apply (div_le_iff₀ hr).2
    nlinarith

lemma sqrt_four_pow (ℓ : ℕ) : Real.sqrt ((4 : ℝ) ^ ℓ) = (2 : ℝ) ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ ℓ), ih,
        show Real.sqrt (4 : ℝ) = 2 by norm_num, pow_succ]

lemma dyadicShellWeight_tail_le {h : ℕ} (hh : 1 ≤ h) {ℓ₀ : ℕ}
    (hfirst : (h : ℝ) < (4 : ℝ) ^ ℓ₀) (k : ℕ) :
    dyadicShellWeight h (ℓ₀ + k) ≤ (1 / 2 : ℝ) ^ k := by
  have hr0 : 0 < (4 : ℝ) ^ ℓ₀ := by positivity
  have hrk : 0 < (4 : ℝ) ^ k := by positivity
  have hmin : min (h : ℝ) (4 * (4 : ℝ) ^ (ℓ₀ + k)) = (h : ℝ) := by
    apply min_eq_left
    have hr : (4 : ℝ) ^ ℓ₀ ≤ (4 : ℝ) ^ (ℓ₀ + k) := by
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ℓ₀ k)
    have hk : 1 ≤ (4 : ℝ) ^ k := by
      exact one_le_pow₀ (by norm_num)
    rw [pow_add]
    nlinarith
  unfold dyadicShellWeight
  rw [hmin]
  have hfrac : (h : ℝ) / (4 : ℝ) ^ (ℓ₀ + k) ≤ 1 / (4 : ℝ) ^ k := by
    rw [pow_add]
    calc
      (h : ℝ) / ((4 : ℝ) ^ ℓ₀ * (4 : ℝ) ^ k) =
          ((h : ℝ) / (4 : ℝ) ^ ℓ₀) / (4 : ℝ) ^ k := by ring
      _ ≤ 1 / (4 : ℝ) ^ k := by
        apply div_le_div_of_nonneg_right _ hrk.le
        exact (div_le_one hr0).2 hfirst.le
  calc
    Real.sqrt ((h : ℝ) / (4 : ℝ) ^ (ℓ₀ + k)) ≤
        Real.sqrt (1 / (4 : ℝ) ^ k) := Real.sqrt_le_sqrt hfrac
    _ = (1 / 2 : ℝ) ^ k := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), sqrt_four_pow]
      simp [div_pow]

lemma sum_range_half_pow_le_two (L : ℕ) :
    (∑ k ∈ Finset.range L, (1 / 2 : ℝ) ^ k) ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hp : 0 ≤ (1 / 2 : ℝ) ^ L := by positivity
  have heq : ((1 / 2 : ℝ) ^ L - 1) / ((1 / 2 : ℝ) - 1) =
      2 * (1 - (1 / 2 : ℝ) ^ L) := by
    field_simp
    ring
  rw [heq]
  nlinarith

/-- The complete dyadic sum has a logarithmic bound independent of the
finite cutoff. -/
theorem sum_dyadicShellWeight_le_log {h : ℕ} (hh : 1 ≤ h) (L : ℕ) :
    (∑ ℓ ∈ Finset.range L, dyadicShellWeight h ℓ) ≤
      4 * (1 + Real.log ((h : ℝ) + 1)) := by
  let ℓ₀ := Nat.log 4 h + 1
  have hfirstNat : h < 4 ^ ℓ₀ := by
    dsimp [ℓ₀]
    exact Nat.lt_pow_succ_log_self (by norm_num) h
  have hfirst : (h : ℝ) < (4 : ℝ) ^ ℓ₀ := by exact_mod_cast hfirstNat
  have hsmall (ℓ : ℕ) (hℓ : ℓ < ℓ₀) : dyadicShellWeight h ℓ ≤ 2 := by
    apply dyadicShellWeight_le_two_of_pow_le hh
    have hle : ℓ ≤ Nat.log 4 h := by dsimp [ℓ₀] at hℓ; omega
    have hp := Nat.pow_le_of_le_log (Nat.ne_of_gt hh) hle
    exact_mod_cast hp
  have hmain : (∑ ℓ ∈ Finset.range L, dyadicShellWeight h ℓ) ≤ 2 * ℓ₀ + 2 := by
    by_cases hL : L ≤ ℓ₀
    · calc
        (∑ ℓ ∈ Finset.range L, dyadicShellWeight h ℓ) ≤
            ∑ _ℓ ∈ Finset.range L, (2 : ℝ) := by
          apply Finset.sum_le_sum
          intro ℓ hℓ
          exact hsmall ℓ ((Finset.mem_range.mp hℓ).trans_le hL)
        _ = 2 * L := by simp [mul_comm]
        _ ≤ 2 * ℓ₀ + 2 := by
          have hLR : (L : ℝ) ≤ (ℓ₀ : ℝ) := by exact_mod_cast hL
          nlinarith
    · have hℓL : ℓ₀ ≤ L := le_of_not_ge hL
      have hsplit : L = ℓ₀ + (L - ℓ₀) := by omega
      rw [hsplit, Finset.sum_range_add]
      have hhead : (∑ ℓ ∈ Finset.range ℓ₀, dyadicShellWeight h ℓ) ≤ 2 * ℓ₀ := by
        calc
          _ ≤ ∑ _ℓ ∈ Finset.range ℓ₀, (2 : ℝ) := by
            apply Finset.sum_le_sum
            intro ℓ hℓ
            exact hsmall ℓ (Finset.mem_range.mp hℓ)
          _ = 2 * ℓ₀ := by simp [mul_comm]
      have htail : (∑ k ∈ Finset.range (L - ℓ₀), dyadicShellWeight h (ℓ₀ + k)) ≤ 2 := by
        calc
          _ ≤ ∑ k ∈ Finset.range (L - ℓ₀), (1 / 2 : ℝ) ^ k := by
            apply Finset.sum_le_sum
            intro k hk
            exact dyadicShellWeight_tail_le hh hfirst k
          _ ≤ 2 := sum_range_half_pow_le_two _
      linarith
  have hlog4 : 1 < Real.log 4 := by
    have h2 := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) zero_le_one
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    norm_num at h2
    rw [h4]
    linarith
  have hklog : (Nat.log 4 h : ℝ) ≤ Real.log (h : ℝ) := by
    have hp := Nat.pow_le_of_le_log (Nat.ne_of_gt hh) (le_refl (Nat.log 4 h))
    have hpR : (4 : ℝ) ^ (Nat.log 4 h) ≤ (h : ℝ) := by exact_mod_cast hp
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (4 : ℝ) ^ (Nat.log 4 h)) hpR
    rw [Real.log_pow] at hlog
    have hk0 : (0 : ℝ) ≤ (Nat.log 4 h : ℝ) := by positivity
    nlinarith
  have hlog0 : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg (by exact_mod_cast hh)
  have hlogmono : Real.log (h : ℝ) ≤ Real.log ((h : ℝ) + 1) := by
    apply Real.log_le_log (by exact_mod_cast (show 0 < h by omega))
    linarith
  dsimp [ℓ₀] at hmain
  push_cast at hmain
  nlinarith

end LargestTypicalDegrees.PoissonMean
