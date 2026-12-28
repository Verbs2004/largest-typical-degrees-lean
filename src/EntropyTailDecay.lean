/-
Rapid decay of exponential squared-logarithm tails.

The entropy argument produces `exp (-c * log(t)^2)`.  For summability and
conditional de-Poissonization it is essential that this dominates no fixed
polynomial scale: it is smaller than every inverse power of `t`.  This file
proves that statement by composing Gaussian decay with `log`, and derives the
natural-number summability consequences.
-/
import Mathlib

open scoped BigOperators Topology NNReal ENNReal
open Finset Filter Asymptotics MeasureTheory Real ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

/-- Every fixed real power is absorbed by `exp (-c log(x)^2)` when `c > 0`. -/
theorem tendsto_rpow_mul_exp_neg_log_sq_atTop {c : ℝ} (hc : 0 < c) (K : ℝ) :
    Tendsto (fun x : ℝ => x ^ K * Real.exp (-c * (Real.log x) ^ 2)) atTop (𝓝 0) := by
  have h := rexp_neg_quadratic_isLittleO_rpow_atTop (a := -c) (by linarith) K 0
  have h0 : Tendsto (fun y : ℝ => Real.exp (-c * y ^ 2 + K * y)) atTop (𝓝 0) := by
    exact h.tendsto_zero_of_tendsto (y := 1) (by simp)
  have hcomp := h0.comp Real.tendsto_log_atTop
  apply hcomp.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp [Function.comp_def]
  rw [Real.rpow_def_of_pos hx, ← Real.exp_add]
  congr 1
  ring

/-- An exponential squared-logarithm tail is little-o of every real power. -/
theorem isLittleO_exp_neg_log_sq_rpow_atTop {c : ℝ} (hc : 0 < c) (K : ℝ) :
    (fun x : ℝ => Real.exp (-c * (Real.log x) ^ 2)) =o[atTop]
      (fun x : ℝ => x ^ K) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have h := tendsto_rpow_mul_exp_neg_log_sq_atTop hc (-K)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxpow : x ^ K ≠ 0 := (Real.rpow_pos_of_pos hx K).ne'
    rw [Real.rpow_neg hx.le]
    field_simp
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx hxzero
    exact (Real.rpow_pos_of_pos hx K).ne' hxzero |>.elim

/-- The same decay at the shifted positive natural parameters `n + 2`. -/
theorem isLittleO_exp_neg_log_sq_natAdd_rpow_atTop {c : ℝ} (hc : 0 < c) (K : ℝ) :
    (fun n : ℕ => Real.exp (-c * (Real.log ((n : ℝ) + 2)) ^ 2)) =o[atTop]
      (fun n : ℕ => ((n : ℝ) + 2) ^ K) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
    apply tendsto_atTop_add_const_right
    exact tendsto_natCast_atTop_atTop
  exact (isLittleO_exp_neg_log_sq_rpow_atTop hc K).comp_tendsto ht

/-- Exponential squared-logarithm tails are summable over the shifted natural
numbers, for every positive coefficient. -/
theorem summable_exp_neg_log_sq_natAdd {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c * (Real.log ((n : ℝ) + 2)) ^ 2)) := by
  have hO := (isLittleO_exp_neg_log_sq_natAdd_rpow_atTop hc (-2 : ℝ)).isBigO
  have hsum : Summable (fun n : ℕ => ((n : ℝ) + 2) ^ (-2 : ℝ)) := by
    have hs : Summable (fun n : ℕ => (((n + 2 : ℕ) : ℝ)) ^ (-2 : ℝ)) := by
      apply (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) 2).2
      exact Real.summable_nat_rpow.mpr (by norm_num)
    apply hs.congr
    intro n
    push_cast
    rfl
  exact summable_of_isBigO_nat hsum hO

/-- A finite constant multiple and a sum of two such tails remain summable. -/
theorem summable_add_mul_exp_neg_log_sq_natAdd {c A B : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => A * Real.exp (-c * (Real.log ((n : ℝ) + 2)) ^ 2) +
      B * Real.exp (-c * (Real.log ((n : ℝ) + 2)) ^ 2)) := by
  exact ((summable_exp_neg_log_sq_natAdd hc).mul_left A).add
    ((summable_exp_neg_log_sq_natAdd hc).mul_left B)

end LargestTypicalDegrees.Concentration

namespace LargestTypicalDegrees.Concentration

/-- Uniform cubic majorant, including the finitely many initial indices.
This is the exact shape consumed by cubic de-Poissonization. -/
theorem exists_cubic_bound_exp_neg_log_sq_natAdd {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      Real.exp (-c * (Real.log ((n : ℝ) + 2)) ^ 2) ≤
        C / (((n + 2 : ℕ) : ℝ) ^ 3) := by
  let f : ℕ → ℝ := fun n => Real.exp (-c * (Real.log ((n : ℝ) + 2)) ^ 2)
  let g : ℕ → ℝ := fun n => ((n : ℝ) + 2) ^ (-3 : ℝ)
  obtain ⟨A, hA⟩ := (isLittleO_exp_neg_log_sq_natAdd_rpow_atTop hc (-3 : ℝ)).isBigO.isBigOWith
  have hev : ∀ᶠ n : ℕ in atTop, ‖f n‖ ≤ A * ‖g n‖ := hA.bound
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let ratio : ℕ → ℝ := fun n => (((n + 2 : ℕ) : ℝ) ^ 3) * f n
  obtain ⟨B, hB⟩ := ((Finset.range N).image ratio).exists_le
  let C : ℝ := max 0 (max A B)
  have hC0 : 0 ≤ C := le_max_left _ _
  have hAC : A ≤ C := (le_max_left A B).trans (le_max_right 0 (max A B))
  have hBC : B ≤ C := (le_max_right A B).trans (le_max_right 0 (max A B))
  have hg (n : ℕ) : g n = 1 / (((n + 2 : ℕ) : ℝ) ^ 3) := by
    dsimp [g]
    rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    push_cast
    simp [one_div]
  refine ⟨C, hC0, fun n => ?_⟩
  by_cases hn : N ≤ n
  · have h := hN n hn
    have hf : ‖f n‖ = f n := by
      dsimp [f]
      rw [abs_of_pos (Real.exp_pos _)]
    have hgnorm : ‖g n‖ = g n := by
      rw [hg]
      exact Real.norm_of_nonneg (by positivity)
    rw [hf, hgnorm, hg] at h
    have hmul := mul_le_mul_of_nonneg_right hAC
      (show 0 ≤ 1 / (((n + 2 : ℕ) : ℝ) ^ 3) by positivity)
    exact h.trans (by simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul)
  · have hnlt : n < N := Nat.lt_of_not_ge hn
    have hmem : ratio n ∈ (Finset.range N).image ratio :=
      Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnlt, rfl⟩
    have h := (hB (ratio n) hmem).trans hBC
    have hden : 0 < (((n + 2 : ℕ) : ℝ) ^ 3) := by positivity
    apply (le_div_iff₀ hden).2
    dsimp [ratio, f] at h
    simpa [mul_comm] using h

end LargestTypicalDegrees.Concentration

namespace LargestTypicalDegrees.Concentration

/-- Uniform cubic control for the sum of the nonlinear-concentration term
and any polynomial exterior-error term of degree at least three. -/
theorem exists_cubic_bound_exp_neg_log_sq_add_inv_pow
    {c A D : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (q : ℕ) (hq : 3 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      A * Real.exp (-c * (Real.log ((n : ℝ) + 2)) ^ 2) +
          D / (((n + 2 : ℕ) : ℝ) ^ q) ≤
        C / (((n + 2 : ℕ) : ℝ) ^ 3) := by
  obtain ⟨C₀, hC₀, htail⟩ := exists_cubic_bound_exp_neg_log_sq_natAdd hc
  refine ⟨A * C₀ + D, by positivity, fun n => ?_⟩
  let d : ℝ := (((n + 2 : ℕ) : ℝ))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : 1 ≤ d := by
    have hn : 1 ≤ n + 2 := by omega
    dsimp [d]
    exact_mod_cast hn
  have hfirst : A * Real.exp (-c * (Real.log ((n : ℝ) + 2)) ^ 2) ≤
      A * (C₀ / d ^ 3) := by
    exact mul_le_mul_of_nonneg_left (htail n) hA
  have hpow : d ^ 3 ≤ d ^ q := pow_le_pow_right₀ hd1 hq
  have hsecond : D / d ^ q ≤ D / d ^ 3 :=
    div_le_div_of_nonneg_left hD (by positivity) hpow
  calc
    A * Real.exp (-c * (Real.log ((n : ℝ) + 2)) ^ 2) + D / d ^ q ≤
        A * (C₀ / d ^ 3) + D / d ^ 3 := add_le_add hfirst hsecond
    _ = (A * C₀ + D) / d ^ 3 := by ring

end LargestTypicalDegrees.Concentration
