/-
The discrete Bessel projection kernel and its off-diagonal evaluation.

The construction uses only the actual integer-order Bessel series in
`BesselJ.lean`.  The probabilistic BOO theorem identifying this kernel with
Poissonized Plancherel measure is not asserted here.
-/
import BesselJ

open scoped BigOperators Topology Nat
open Finset Filter

namespace LargestTypicalDegrees

/-- Shifted products of Bessel functions are absolutely summable. -/
theorem summable_besselJ_shift_mul (p q : ℕ) (x : ℝ) :
    Summable (fun k : ℕ => besselJ (p + k) x * besselJ (q + k) x) := by
  let r : ℝ := ‖x‖ / 2
  let C : ℝ := Real.exp (r ^ 2)
  apply Summable.of_norm_bounded
    (g := fun k : ℕ => (r ^ (p + q) * C ^ 2) * ((r ^ 2) ^ k / Nat.factorial k))
    ((Real.summable_pow_div_factorial (r ^ 2)).mul_left _)
  intro k
  have hr : 0 ≤ r := by positivity
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have h0 := norm_besselJ_le (p + k) x
  have h1 := norm_besselJ_le (q + k) x
  have hfacNat : Nat.factorial k ≤
      Nat.factorial (p + k) * Nat.factorial (q + k) := by
    calc
      Nat.factorial k ≤ Nat.factorial (p + k) := by
        apply Nat.factorial_le
        omega
      _ ≤ Nat.factorial (p + k) * Nat.factorial (q + k) := by
        exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have hfac : (Nat.factorial k : ℝ) ≤
      (Nat.factorial (p + k) : ℝ) * (Nat.factorial (q + k) : ℝ) := by
    exact_mod_cast hfacNat
  have hpow : r ^ (p + k) * r ^ (q + k) = r ^ (p + q) * (r ^ 2) ^ k := by
    rw [pow_add, pow_add, ← pow_mul]
    ring
  calc
    ‖besselJ (p + k) x * besselJ (q + k) x‖ =
        ‖besselJ (p + k) x‖ * ‖besselJ (q + k) x‖ := norm_mul _ _
    _ ≤ ((r ^ (p + k) / Nat.factorial (p + k)) * C) *
        ((r ^ (q + k) / Nat.factorial (q + k)) * C) := by
      apply mul_le_mul h0 h1 (norm_nonneg _) (by positivity)
    _ = (r ^ (p + q) * (r ^ 2) ^ k * C ^ 2) /
        (Nat.factorial (p + k) * Nat.factorial (q + k) : ℝ) := by
      field_simp
      linear_combination C ^ 2 * hpow
    _ ≤ (r ^ (p + q) * (r ^ 2) ^ k * C ^ 2) / Nat.factorial k := by
      apply div_le_div_of_nonneg_left _ (by positivity) hfac
      positivity
    _ = (r ^ (p + q) * C ^ 2) * ((r ^ 2) ^ k / Nat.factorial k) := by
      field_simp

/-- The cross term whose sum defines the projection kernel. -/
noncomputable def besselProjectionTerm (p q : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  besselJ (p + k + 1) x * besselJ (q + k + 1) x

/-- The discrete Wronskian which telescopes the projection-kernel sum. -/
noncomputable def besselWronskian (p q : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  besselJ (p + k) x * besselJ (q + k + 1) x -
    besselJ (p + k + 1) x * besselJ (q + k) x

/-- One recurrence step for the projection-kernel cross terms. -/
theorem besselProjectionTerm_eq_wronskian_sub (p q : ℕ) (x : ℝ) (k : ℕ) :
    ((p : ℝ) - (q : ℝ)) * besselProjectionTerm p q x k =
      (x / 2) * (besselWronskian p q x k - besselWronskian p q x (k + 1)) := by
  have hp := besselJ_recurrence_scaled (p + k) x
  have hq := besselJ_recurrence_scaled (q + k) x
  push_cast at hp hq ⊢
  simp only [besselProjectionTerm, besselWronskian]
  linear_combination besselJ (q + k + 1) x * hp - besselJ (p + k + 1) x * hq

/-- Finite telescoping form of the off-diagonal projection-kernel identity. -/
theorem sum_range_besselProjectionTerm (p q : ℕ) (x : ℝ) (N : ℕ) :
    ((p : ℝ) - (q : ℝ)) * (∑ k ∈ range N, besselProjectionTerm p q x k) =
      (x / 2) * (besselWronskian p q x 0 - besselWronskian p q x N) := by
  rw [← sum_range_sub' (besselWronskian p q x) N, Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  exact besselProjectionTerm_eq_wronskian_sub p q x k

/-- The projection-kernel cross terms are summable. -/
theorem summable_besselProjectionTerm (p q : ℕ) (x : ℝ) :
    Summable (besselProjectionTerm p q x) := by
  unfold besselProjectionTerm
  convert summable_besselJ_shift_mul (p + 1) (q + 1) x using 1
  ext k
  have hp : p + k + 1 = (p + 1) + k := by omega
  have hq : q + k + 1 = (q + 1) + k := by omega
  rw [hp, hq]

/-- The discrete Wronskian vanishes at infinity. -/
theorem tendsto_besselWronskian_atTop (p q : ℕ) (x : ℝ) :
    Tendsto (besselWronskian p q x) atTop (𝓝 0) := by
  have hJ := tendsto_besselJ_atTop x
  have hp0 : Tendsto (fun k : ℕ => besselJ (p + k) x) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.add_comm] using hJ.comp (tendsto_add_atTop_nat p)
  have hp1 : Tendsto (fun k : ℕ => besselJ (p + k + 1) x) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hJ.comp (tendsto_add_atTop_nat (p + 1))
  have hq0 : Tendsto (fun k : ℕ => besselJ (q + k) x) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.add_comm] using hJ.comp (tendsto_add_atTop_nat q)
  have hq1 : Tendsto (fun k : ℕ => besselJ (q + k + 1) x) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hJ.comp (tendsto_add_atTop_nat (q + 1))
  unfold besselWronskian
  simpa only [zero_mul, sub_zero] using (hp0.mul hq1).sub (hp1.mul hq0)

/-- The BOO projection-kernel series on nonnegative integer indices. -/
noncomputable def besselProjectionNat (p q : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, besselProjectionTerm p q (2 * t) k

/-- Off-diagonal evaluation of the actual Bessel projection kernel. -/
theorem besselProjectionNat_eq_offDiag {p q : ℕ} (hpq : p ≠ q) (t : ℝ) :
    besselProjectionNat p q t =
      t * (besselJ p (2 * t) * besselJ (q + 1) (2 * t) -
        besselJ (p + 1) (2 * t) * besselJ q (2 * t)) / ((p : ℝ) - (q : ℝ)) := by
  have hpqR : (p : ℝ) ≠ (q : ℝ) := by exact_mod_cast hpq
  have hpq0 : (p : ℝ) - (q : ℝ) ≠ 0 := sub_ne_zero.mpr hpqR
  have hsum := (summable_besselProjectionTerm p q (2 * t)).hasSum
  have hlim1 := hsum.tendsto_sum_nat.const_mul ((p : ℝ) - (q : ℝ))
  have hW := tendsto_besselWronskian_atTop p q (2 * t)
  have hlim0 : Tendsto (fun N : ℕ =>
      t * (besselWronskian p q (2 * t) 0 - besselWronskian p q (2 * t) N)) atTop
      (𝓝 (t * besselWronskian p q (2 * t) 0)) := by
    convert (tendsto_const_nhds.sub hW).const_mul t using 1
    simp
  have hlim2 : Tendsto (fun N : ℕ => ((p : ℝ) - (q : ℝ)) *
      (∑ k ∈ range N, besselProjectionTerm p q (2 * t) k)) atTop
      (𝓝 (t * besselWronskian p q (2 * t) 0)) := by
    apply hlim0.congr'
    filter_upwards [Filter.Eventually.of_forall (sum_range_besselProjectionTerm p q (2 * t))]
    intro N hN
    rw [hN]
    ring
  have heq := tendsto_nhds_unique hlim1 hlim2
  change (∑' k : ℕ, besselProjectionTerm p q (2 * t) k) = _
  apply (eq_div_iff hpq0).2
  simp only [besselWronskian, Nat.add_zero] at heq
  linear_combination heq

end LargestTypicalDegrees
