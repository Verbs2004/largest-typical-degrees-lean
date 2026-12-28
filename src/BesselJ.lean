/-
Integer-order Bessel functions of the first kind, via their power series.

This module supplies the analytic input missing from BesselTelescoping:
summability, the three-term recurrence, and decay in the order.  No Bessel
function or asymptotic statement is assumed.
-/
import BesselTelescoping

open scoped BigOperators Topology Nat
open Filter

namespace LargestTypicalDegrees

/-- The `m`-th summand in the classical series for `J_n(x)`. -/
noncomputable def besselTerm (n : ℕ) (x : ℝ) (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (x / 2) ^ (2 * m + n) /
    (Nat.factorial m * Nat.factorial (m + n) : ℕ)

/-- The Bessel function of the first kind of nonnegative integer order. -/
noncomputable def besselJ (n : ℕ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, besselTerm n x m

/-- A uniform factorial majorant for the terms of the Bessel series. -/
theorem norm_besselTerm_le (n : ℕ) (x : ℝ) (m : ℕ) :
    ‖besselTerm n x m‖ ≤ ((‖x‖ / 2) ^ n / Nat.factorial n) *
      (((‖x‖ / 2) ^ 2) ^ m / Nat.factorial m) := by
  let r : ℝ := ‖x‖ / 2
  have hr : 0 ≤ r := by positivity
  have hfac : (Nat.factorial n * Nat.factorial m : ℝ) ≤
      (Nat.factorial m * Nat.factorial (m + n) : ℝ) := by
    norm_cast
    calc
      Nat.factorial n * Nat.factorial m =
          Nat.factorial m * Nat.factorial n := Nat.mul_comm _ _
      _ ≤ Nat.factorial m * Nat.factorial (m + n) := by
        apply Nat.mul_le_mul_left
        apply Nat.factorial_le
        omega
  simp only [besselTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Real.norm_natCast]
  have hpow : r ^ n * (r ^ 2) ^ m = r ^ (2 * m + n) := by
    rw [← pow_mul, pow_add]
    exact mul_comm _ _
  calc
    (‖x‖ / ‖(2 : ℝ)‖) ^ (2 * m + n) /
        ↑(Nat.factorial m * Nat.factorial (m + n)) =
        r ^ (2 * m + n) /
          (Nat.factorial m * Nat.factorial (m + n) : ℝ) := by simp [r]
    _ ≤ r ^ (2 * m + n) / (Nat.factorial n * Nat.factorial m : ℝ) := by
      exact div_le_div_of_nonneg_left (pow_nonneg hr _) (by positivity) hfac
    _ = (r ^ n / Nat.factorial n) *
        ((r ^ 2) ^ m / Nat.factorial m) := by
      rw [div_mul_div_comm, ← hpow]

/-- The Bessel power series converges absolutely for every real argument. -/
theorem summable_besselTerm (n : ℕ) (x : ℝ) : Summable (besselTerm n x) := by
  apply Summable.of_norm_bounded
    (g := fun m : ℕ => ((‖x‖ / 2) ^ n / Nat.factorial n) *
      (((‖x‖ / 2) ^ 2) ^ m / Nat.factorial m))
    ((Real.summable_pow_div_factorial ((‖x‖ / 2) ^ 2)).mul_left _)
  exact norm_besselTerm_le n x

/-- The classical three-term recurrence, in the scaled variable `x / 2`. -/
theorem besselJ_recurrence_scaled (n : ℕ) (x : ℝ) :
    (n + 1 : ℝ) * besselJ (n + 1) x =
      (x / 2) * (besselJ n x + besselJ (n + 2) x) := by
  let r : ℝ := x / 2
  have h0 : (n + 1 : ℝ) * besselTerm (n + 1) x 0 =
      r * besselTerm n x 0 := by
    simp [besselTerm, r, Nat.factorial_succ]
    field_simp
    ring
  have htail (m : ℕ) :
      (n + 1 : ℝ) * besselTerm (n + 1) x (m + 1) =
        r * besselTerm n x (m + 1) + r * besselTerm (n + 2) x m := by
    have he1 : m + 1 + (n + 1) = (m + 1 + n) + 1 := by omega
    have he2 : m + (n + 2) = (m + 1 + n) + 1 := by omega
    simp only [besselTerm]
    rw [he1, he2]
    simp [r, Nat.factorial_succ, pow_succ, pow_add]
    field_simp
    ring
  have hn : Summable (besselTerm n x) := summable_besselTerm n x
  have hn1 : Summable (besselTerm (n + 1) x) := summable_besselTerm (n + 1) x
  have hn2 : Summable (besselTerm (n + 2) x) := summable_besselTerm (n + 2) x
  have hshift : Summable (fun m => besselTerm n x (m + 1)) :=
    (summable_nat_add_iff 1).2 hn
  calc
    (n + 1 : ℝ) * besselJ (n + 1) x =
        (n + 1 : ℝ) * besselTerm (n + 1) x 0 +
          ∑' m, (n + 1 : ℝ) * besselTerm (n + 1) x (m + 1) := by
      rw [besselJ, hn1.tsum_eq_zero_add, mul_add, tsum_mul_left]
    _ = r * besselTerm n x 0 +
          ∑' m, (r * besselTerm n x (m + 1) + r * besselTerm (n + 2) x m) := by
      rw [h0]
      congr 1
      apply tsum_congr
      exact htail
    _ = r * (besselTerm n x 0 + ∑' m, besselTerm n x (m + 1)) +
          r * ∑' m, besselTerm (n + 2) x m := by
      rw [(hshift.mul_left r).tsum_add (hn2.mul_left r), tsum_mul_left, tsum_mul_left]
      ring
    _ = (x / 2) * (besselJ n x + besselJ (n + 2) x) := by
      rw [show besselJ n x = besselTerm n x 0 +
        ∑' m, besselTerm n x (m + 1) from hn.tsum_eq_zero_add]
      change r * (besselTerm n x 0 + ∑' m, besselTerm n x (m + 1)) +
        r * (∑' m, besselTerm (n + 2) x m) =
          r * ((besselTerm n x 0 + ∑' m, besselTerm n x (m + 1)) +
            ∑' m, besselTerm (n + 2) x m)
      ring

/-- The order decay bound `|J_n(x)| ≤ (|x|/2)^n exp((|x|/2)^2) / n!`. -/
theorem norm_besselJ_le (n : ℕ) (x : ℝ) :
    ‖besselJ n x‖ ≤ ((‖x‖ / 2) ^ n / Nat.factorial n) *
      Real.exp ((‖x‖ / 2) ^ 2) := by
  let r : ℝ := ‖x‖ / 2
  have hs : Summable (fun m => ‖besselTerm n x m‖) :=
    (summable_besselTerm n x).norm
  have hg : Summable (fun m : ℕ => (r ^ n / Nat.factorial n) *
      ((r ^ 2) ^ m / Nat.factorial m)) :=
    (Real.summable_pow_div_factorial (r ^ 2)).mul_left _
  calc
    ‖besselJ n x‖ = ‖∑' m, besselTerm n x m‖ := rfl
    _ ≤ ∑' m, ‖besselTerm n x m‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' m, (r ^ n / Nat.factorial n) *
        ((r ^ 2) ^ m / Nat.factorial m) :=
      Summable.tsum_le_tsum (norm_besselTerm_le n x) hs hg
    _ = (r ^ n / Nat.factorial n) * Real.exp (r ^ 2) := by
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ]
      congr 1
      exact (NormedSpace.expSeries_div_hasSum_exp (r ^ 2)).tsum_eq

/-- The classical three-term recurrence for the actual Bessel functions. -/
theorem besselJ_threeTermRecurrence (x : ℝ) (n : ℕ) :
    2 * (n + 1 : ℝ) * besselJ (n + 1) x =
      x * (besselJ n x + besselJ (n + 2) x) := by
  have h := besselJ_recurrence_scaled n x
  linear_combination 2 * h

/-- For every fixed argument, `J_n(x)` tends to zero as the order tends to infinity. -/
theorem tendsto_besselJ_atTop (x : ℝ) :
    Tendsto (fun n => besselJ n x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun n => norm_nonneg _) (norm_besselJ_le · x)
  simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (‖x‖ / 2)).mul_const
    (Real.exp ((‖x‖ / 2) ^ 2))

/-- The extra linear factor in the telescoping term does not destroy factorial decay. -/
theorem norm_weighted_besselJ_mul_le (n : ℕ) (x : ℝ) :
    ‖(2 * (n : ℝ) + 1) * besselJ n x * besselJ (n + 1) x‖ ≤
      (3 * (‖x‖ / 2) * Real.exp ((‖x‖ / 2) ^ 2) ^ 2) *
        (((‖x‖ / 2) ^ 2) ^ n / Nat.factorial n) := by
  let r : ℝ := ‖x‖ / 2
  let C : ℝ := Real.exp (r ^ 2)
  have hr : 0 ≤ r := by positivity
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hfac : (2 * (n : ℝ) + 1) / Nat.factorial (n + 1) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have hself : n + 1 ≤ Nat.factorial (n + 1) := Nat.self_le_factorial _
    have hselfR : (n + 1 : ℝ) ≤ (Nat.factorial (n + 1) : ℝ) := by exact_mod_cast hself
    nlinarith
  calc
    ‖(2 * (n : ℝ) + 1) * besselJ n x * besselJ (n + 1) x‖ =
        (2 * (n : ℝ) + 1) * ‖besselJ n x‖ * ‖besselJ (n + 1) x‖ := by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ (2 * (n : ℝ) + 1) * ((r ^ n / Nat.factorial n) * C) *
        ((r ^ (n + 1) / Nat.factorial (n + 1)) * C) := by
      have h0 := norm_besselJ_le n x
      have h1 := norm_besselJ_le (n + 1) x
      change (2 * (n : ℝ) + 1) * ‖besselJ n x‖ * ‖besselJ (n + 1) x‖ ≤ _
      gcongr
    _ = (r ^ (2 * n + 1) * C ^ 2 / Nat.factorial n) *
        ((2 * (n : ℝ) + 1) / Nat.factorial (n + 1)) := by
      field_simp
      ring
    _ ≤ (r ^ (2 * n + 1) * C ^ 2 / Nat.factorial n) * 3 := by
      gcongr
    _ = (3 * r * C ^ 2) * ((r ^ 2) ^ n / Nat.factorial n) := by
      rw [← pow_mul]
      field_simp
      ring

/-- The cross term in `besselT` tends to zero for the actual Bessel series. -/
theorem tendsto_weighted_besselJ_mul_atTop (x : ℝ) :
    Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) * besselJ n x * besselJ (n + 1) x)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun n => norm_nonneg _) (norm_weighted_besselJ_mul_le · x)
  convert (FloorSemiring.tendsto_pow_div_factorial_atTop ((‖x‖ / 2) ^ 2)).const_mul
      (3 * (‖x‖ / 2) * Real.exp ((‖x‖ / 2) ^ 2) ^ 2) using 1
  simp

/-- The telescoping term tends to zero for the actual Bessel functions. -/
theorem tendsto_besselT_besselJ_atTop (x : ℝ) :
    Tendsto (besselT x (fun n => besselJ n x)) atTop (𝓝 0) := by
  have h0 := tendsto_besselJ_atTop x
  have h1 : Tendsto (fun n : ℕ => besselJ (n + 1) x) atTop (𝓝 0) :=
    h0.comp (tendsto_add_atTop_nat 1)
  have hsum : Tendsto (fun n : ℕ => besselJ n x ^ 2 + besselJ (n + 1) x ^ 2)
      atTop (𝓝 0) := by
    convert (h0.pow 2).add (h1.pow 2) using 1
    simp
  have hcross := tendsto_weighted_besselJ_mul_atTop x
  have h := (hsum.const_mul (x ^ 2 / 2)).sub (hcross.const_mul (x / 2))
  convert h using 1
  · funext n
    simp only [besselT]
    ring
  · simp

/-- The exact weighted Bessel-square identity (5.7), now without abstract
recurrence or decay hypotheses. -/
theorem tsum_besselJ_weighted_sq (x : ℝ) :
    (∑' k : ℕ, (k + 1 : ℝ) * besselJ (k + 1) x ^ 2) =
      x ^ 2 / 2 * (besselJ 0 x ^ 2 + besselJ 1 x ^ 2) -
        x / 2 * besselJ 0 x * besselJ 1 x := by
  apply tsum_bessel_weighted_sq (J := fun n => besselJ n x)
  · intro n
    exact besselJ_threeTermRecurrence x n
  · exact tendsto_besselT_besselJ_atTop x

/-- Summability of the weighted squares of the actual Bessel functions. -/
theorem summable_besselJ_weighted_sq (x : ℝ) :
    Summable (fun k : ℕ => (k + 1 : ℝ) * besselJ (k + 1) x ^ 2) :=
  (hasSum_bessel_weighted_sq (J := fun n => besselJ n x)
    (fun n => besselJ_threeTermRecurrence x n)
    (tendsto_besselT_besselJ_atTop x)).summable

end LargestTypicalDegrees
