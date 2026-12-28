/-
Base-two dyadic shell sums with square-root weights.
-/
import DyadicShellSum

open scoped BigOperators Topology Real
open Finset Filter

namespace LargestTypicalDegrees.PoissonMean

/-- Weight of the base-two shell `r = 2^ℓ`, with `s = min h (4r)`. -/
noncomputable def dyadicShellWeight2 (h : ℕ) (ℓ : ℕ) : ℝ :=
  Real.sqrt (min (h : ℝ) (4 * (2 : ℝ) ^ ℓ) / (2 : ℝ) ^ ℓ)

lemma dyadicShellWeight2_le_two_of_pow_le {h : ℕ} (hh : 1 ≤ h) {ℓ : ℕ}
    (hℓ : (2 : ℝ) ^ ℓ ≤ (h : ℝ)) :
    dyadicShellWeight2 h ℓ ≤ 2 := by
  have hr : 0 < (2 : ℝ) ^ ℓ := by positivity
  unfold dyadicShellWeight2
  apply (Real.sqrt_le_iff).2
  constructor
  · norm_num
  · have hm : min (h : ℝ) (4 * (2 : ℝ) ^ ℓ) ≤ 4 * (2 : ℝ) ^ ℓ :=
      min_le_right _ _
    apply (div_le_iff₀ hr).2
    nlinarith

lemma sqrt_two_pow (ℓ : ℕ) : Real.sqrt ((2 : ℝ) ^ ℓ) = (Real.sqrt 2) ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ), ih,
        pow_succ]

lemma dyadicShellWeight2_tail_le {h : ℕ} (hh : 1 ≤ h) {ℓ₀ : ℕ}
    (hfirst : (h : ℝ) < (2 : ℝ) ^ ℓ₀) (k : ℕ) :
    dyadicShellWeight2 h (ℓ₀ + k) ≤ (1 / Real.sqrt 2) ^ k := by
  have hr0 : 0 < (2 : ℝ) ^ ℓ₀ := by positivity
  have hrk : 0 < (2 : ℝ) ^ k := by positivity
  have hmin : min (h : ℝ) (4 * (2 : ℝ) ^ (ℓ₀ + k)) = (h : ℝ) := by
    apply min_eq_left
    have hr : (2 : ℝ) ^ ℓ₀ ≤ (2 : ℝ) ^ (ℓ₀ + k) := by
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ℓ₀ k)
    have hk : 1 ≤ (2 : ℝ) ^ k := by
      exact one_le_pow₀ (by norm_num)
    rw [pow_add]
    nlinarith
  unfold dyadicShellWeight2
  rw [hmin]
  have hfrac : (h : ℝ) / (2 : ℝ) ^ (ℓ₀ + k) ≤ 1 / (2 : ℝ) ^ k := by
    rw [pow_add]
    calc
      (h : ℝ) / ((2 : ℝ) ^ ℓ₀ * (2 : ℝ) ^ k) =
          ((h : ℝ) / (2 : ℝ) ^ ℓ₀) / (2 : ℝ) ^ k := by ring
      _ ≤ 1 / (2 : ℝ) ^ k := by
        apply div_le_div_of_nonneg_right _ hrk.le
        exact (div_le_one hr0).2 hfirst.le
  calc
    Real.sqrt ((h : ℝ) / (2 : ℝ) ^ (ℓ₀ + k)) ≤
        Real.sqrt (1 / (2 : ℝ) ^ k) := Real.sqrt_le_sqrt hfrac
    _ = (1 / Real.sqrt 2) ^ k := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), sqrt_two_pow]
      simp [div_pow]

lemma inv_sqrt_two_le_three_quarters : 1 / Real.sqrt 2 ≤ (3 / 4 : ℝ) := by
  have hs : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).2
    norm_num
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4 / 3) hs
  norm_num at h ⊢
  exact h

lemma sum_range_three_quarter_pow_le_four (L : ℕ) :
    (∑ k ∈ Finset.range L, (3 / 4 : ℝ) ^ k) ≤ 4 := by
  rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
  have hp : 0 ≤ (3 / 4 : ℝ) ^ L := by positivity
  have heq : ((3 / 4 : ℝ) ^ L - 1) / ((3 / 4 : ℝ) - 1) =
      4 * (1 - (3 / 4 : ℝ) ^ L) := by
    field_simp
    ring
  rw [heq]
  nlinarith

lemma sum_range_inv_sqrt_two_pow_le_four (L : ℕ) :
    (∑ k ∈ Finset.range L, (1 / Real.sqrt 2) ^ k) ≤ 4 := by
  calc
    _ ≤ ∑ k ∈ Finset.range L, (3 / 4 : ℝ) ^ k := by
      apply Finset.sum_le_sum
      intro k hk
      exact pow_le_pow_left₀ (by positivity) inv_sqrt_two_le_three_quarters k
    _ ≤ 4 := sum_range_three_quarter_pow_le_four L

/-- Base-two dyadic sum, with a logarithmic bound independent of the cutoff. -/
theorem sum_dyadicShellWeight2_le_log {h : ℕ} (hh : 1 ≤ h) (L : ℕ) :
    (∑ ℓ ∈ Finset.range L, dyadicShellWeight2 h ℓ) ≤
      6 * (1 + Real.log ((h : ℝ) + 1)) := by
  let ℓ₀ := Nat.log 2 h + 1
  have hfirstNat : h < 2 ^ ℓ₀ := by
    dsimp [ℓ₀]
    exact Nat.lt_pow_succ_log_self (by norm_num) h
  have hfirst : (h : ℝ) < (2 : ℝ) ^ ℓ₀ := by exact_mod_cast hfirstNat
  have hsmall (ℓ : ℕ) (hℓ : ℓ < ℓ₀) : dyadicShellWeight2 h ℓ ≤ 2 := by
    apply dyadicShellWeight2_le_two_of_pow_le hh
    have hle : ℓ ≤ Nat.log 2 h := by dsimp [ℓ₀] at hℓ; omega
    have hp := Nat.pow_le_of_le_log (Nat.ne_of_gt hh) hle
    exact_mod_cast hp
  have hmain : (∑ ℓ ∈ Finset.range L, dyadicShellWeight2 h ℓ) ≤ 2 * ℓ₀ + 4 := by
    by_cases hL : L ≤ ℓ₀
    · calc
        (∑ ℓ ∈ Finset.range L, dyadicShellWeight2 h ℓ) ≤
            ∑ _ℓ ∈ Finset.range L, (2 : ℝ) := by
          apply Finset.sum_le_sum
          intro ℓ hℓ
          exact hsmall ℓ ((Finset.mem_range.mp hℓ).trans_le hL)
        _ = 2 * L := by simp [mul_comm]
        _ ≤ 2 * ℓ₀ + 4 := by
          have hLR : (L : ℝ) ≤ (ℓ₀ : ℝ) := by exact_mod_cast hL
          nlinarith
    · have hℓL : ℓ₀ ≤ L := le_of_not_ge hL
      have hsplit : L = ℓ₀ + (L - ℓ₀) := by omega
      rw [hsplit, Finset.sum_range_add]
      have hhead : (∑ ℓ ∈ Finset.range ℓ₀, dyadicShellWeight2 h ℓ) ≤ 2 * ℓ₀ := by
        calc
          _ ≤ ∑ _ℓ ∈ Finset.range ℓ₀, (2 : ℝ) := by
            apply Finset.sum_le_sum
            intro ℓ hℓ
            exact hsmall ℓ (Finset.mem_range.mp hℓ)
          _ = 2 * ℓ₀ := by simp [mul_comm]
      have htail : (∑ k ∈ Finset.range (L - ℓ₀), dyadicShellWeight2 h (ℓ₀ + k)) ≤ 4 := by
        calc
          _ ≤ ∑ k ∈ Finset.range (L - ℓ₀), (1 / Real.sqrt 2) ^ k := by
            apply Finset.sum_le_sum
            intro k hk
            exact dyadicShellWeight2_tail_le hh hfirst k
          _ ≤ 4 := sum_range_inv_sqrt_two_pow_le_four _
      linarith
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) zero_le_one
    norm_num at h ⊢
    exact h
  have hklog : (Nat.log 2 h : ℝ) ≤ 2 * Real.log (h : ℝ) := by
    have hp := Nat.pow_le_of_le_log (Nat.ne_of_gt hh) (le_refl (Nat.log 2 h))
    have hpR : (2 : ℝ) ^ (Nat.log 2 h) ≤ (h : ℝ) := by exact_mod_cast hp
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 h)) hpR
    rw [Real.log_pow] at hlog
    have hk0 : (0 : ℝ) ≤ (Nat.log 2 h : ℝ) := by positivity
    nlinarith
  have hlog0 : 0 ≤ Real.log (h : ℝ) := Real.log_nonneg (by exact_mod_cast hh)
  have hlogmono : Real.log (h : ℝ) ≤ Real.log ((h : ℝ) + 1) := by
    apply Real.log_le_log (by exact_mod_cast (show 0 < h by omega))
    linarith
  dsimp [ℓ₀] at hmain
  push_cast at hmain
  nlinarith

end LargestTypicalDegrees.PoissonMean
