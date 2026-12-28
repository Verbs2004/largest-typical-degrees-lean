/-
Sharper factorial majorants for the actual Bessel power series, and an
explicit exponential tail in the far-order regime.
-/
import BesselJ

open scoped BigOperators Topology Nat
open Filter

namespace LargestTypicalDegrees

/-- A sharpened termwise factorial majorant.  The extra factor `(n+1)^m` in
the denominator is the key improvement over `norm_besselTerm_le`. -/
theorem norm_besselTerm_le_div_add_one (n : ℕ) (x : ℝ) (m : ℕ) :
    ‖besselTerm n x m‖ ≤ ((‖x‖ / 2) ^ n / Nat.factorial n) *
      (((‖x‖ / 2) ^ 2 / (n + 1)) ^ m / Nat.factorial m) := by
  set r : ℝ := ‖x‖ / 2 with hrdef
  have hr : 0 ≤ r := by positivity
  have hfacNat : Nat.factorial n * (n + 1) ^ m ≤ (m + n).factorial := by
    simpa [Nat.add_comm] using
      (Nat.factorial_mul_pow_le_factorial (m := n) (n := m))
  have hfac : ((Nat.factorial n * (n + 1) ^ m * Nat.factorial m : ℕ) : ℝ) ≤
      ((Nat.factorial m * (m + n).factorial : ℕ) : ℝ) := by
    have h := Nat.mul_le_mul_left (Nat.factorial m) hfacNat
    exact_mod_cast (by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h)
  have hpow : r ^ n * (r ^ 2) ^ m = r ^ (2 * m + n) := by
    rw [← pow_mul, pow_add]
    exact mul_comm _ _
  simp only [besselTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, Real.norm_natCast]
  calc
    (‖x‖ / ‖(2 : ℝ)‖) ^ (2 * m + n) /
        ↑(Nat.factorial m * (m + n).factorial) =
        r ^ (2 * m + n) /
          ((Nat.factorial m * (m + n).factorial : ℕ) : ℝ) := by simp [r]
    _ ≤ r ^ (2 * m + n) /
        ((Nat.factorial n * (n + 1) ^ m * Nat.factorial m : ℕ) : ℝ) := by
      exact div_le_div_of_nonneg_left (pow_nonneg hr _) (by positivity) hfac
    _ = (r ^ n / Nat.factorial n) *
        ((r ^ 2 / (n + 1)) ^ m / Nat.factorial m) := by
      simp only [div_pow, div_div]
      rw [div_mul_div_comm, ← hpow]
      push_cast
      ring

/-- Sharper exponential majorant for `J_n(x)`, with `x²/(n+1)` rather than
`x²` in the exponential. -/
theorem norm_besselJ_le_exp_div_add_one (n : ℕ) (x : ℝ) :
    ‖besselJ n x‖ ≤ ((‖x‖ / 2) ^ n / Nat.factorial n) *
      Real.exp ((‖x‖ / 2) ^ 2 / (n + 1)) := by
  let r : ℝ := ‖x‖ / 2
  have hs : Summable (fun m => ‖besselTerm n x m‖) :=
    (summable_besselTerm n x).norm
  have hg : Summable (fun m : ℕ => (r ^ n / Nat.factorial n) *
      ((r ^ 2 / (n + 1)) ^ m / Nat.factorial m)) :=
    (Real.summable_pow_div_factorial (r ^ 2 / (n + 1))).mul_left _
  calc
    ‖besselJ n x‖ = ‖∑' m, besselTerm n x m‖ := rfl
    _ ≤ ∑' m, ‖besselTerm n x m‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' m, (r ^ n / Nat.factorial n) *
        ((r ^ 2 / (n + 1)) ^ m / Nat.factorial m) := by
      apply Summable.tsum_le_tsum _ hs hg
      exact norm_besselTerm_le_div_add_one n x
    _ = (r ^ n / Nat.factorial n) * Real.exp (r ^ 2 / (n + 1)) := by
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ]
      congr 1
      exact (NormedSpace.expSeries_div_hasSum_exp (r ^ 2 / (n + 1))).tsum_eq

/-- Stirling's global lower bound, with the square-root factor discarded. -/
lemma pow_div_factorial_le_exp_one_mul_div (n : ℕ) (hn : n ≠ 0) {r : ℝ}
    (hr : 0 ≤ r) :
    r ^ n / Nat.factorial n ≤ (Real.exp 1 * r / (n : ℝ)) ^ n := by
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) := by
    apply Real.one_le_sqrt.mpr
    nlinarith [Real.pi_gt_three]
  have hA0 : 0 ≤ ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hfacA : ((n : ℝ) / Real.exp 1) ^ n ≤ (Nat.factorial n : ℝ) := by
    calc
      ((n : ℝ) / Real.exp 1) ^ n ≤
          Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
        exact le_mul_of_one_le_left hA0 hsqrt
      _ ≤ (Nat.factorial n : ℝ) := Stirling.le_factorial_stirling n
  calc
    r ^ n / Nat.factorial n ≤ r ^ n / ((n : ℝ) / Real.exp 1) ^ n := by
      exact div_le_div_of_nonneg_left (pow_nonneg hr _) (by positivity) hfacA
    _ = (Real.exp 1 * r / (n : ℝ)) ^ n := by
      simp only [div_pow, mul_pow]
      field_simp [hnR.ne', Real.exp_ne_zero]

/-- The explicit rate in the far-order Bessel tail below. -/
noncomputable def besselFarTailConst : ℝ := Real.log 4 - 17 / 16

lemma besselFarTailConst_pos : 0 < besselFarTailConst := by
  have h2 : (2 / 3 : ℝ) ≤ Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) zero_le_one
    norm_num at h ⊢
    exact h
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  dsimp [besselFarTailConst]
  rw [h4]
  linarith

/-- **Far-order exponential Bessel tail.**  If `r = ‖x‖/2`, `n ≠ 0`, and
`4*r ≤ n`, then `‖J_n(x)‖ ≤ exp(-c*n)` with `c = log 4 - 17/16 > 0`.
This is deliberately a far-order result; it does not assert the paper's more
delicate estimate in the Airy/edge regime `n = 2t + O(t^(1/3))`. -/
theorem norm_besselJ_le_far (n : ℕ) (x : ℝ) (hn : n ≠ 0)
    (hfar : 4 * (‖x‖ / 2) ≤ (n : ℝ)) :
    ‖besselJ n x‖ ≤ Real.exp (-besselFarTailConst * (n : ℝ)) := by
  set r : ℝ := ‖x‖ / 2 with hrdef
  have hr : 0 ≤ r := by positivity
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hrn : r ≤ (n : ℝ) / 4 := by linarith
  have harg : r ^ 2 / ((n : ℝ) + 1) ≤ (n : ℝ) / 16 := by
    have hrsq : r ^ 2 ≤ ((n : ℝ) / 4) ^ 2 := pow_le_pow_left₀ hr hrn 2
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      (by norm_num : (0 : ℝ) < 16)).2
    nlinarith
  have hexp : Real.exp (r ^ 2 / ((n : ℝ) + 1)) ≤ Real.exp ((n : ℝ) / 16) :=
    Real.exp_le_exp.mpr harg
  have hfac := pow_div_factorial_le_exp_one_mul_div n hn hr
  have hbase0 : 0 ≤ Real.exp 1 * r / (n : ℝ) := by positivity
  have hbase : Real.exp 1 * r / (n : ℝ) ≤ Real.exp 1 / 4 := by
    calc
      Real.exp 1 * r / (n : ℝ) = Real.exp 1 * (r / (n : ℝ)) := by ring
      _ ≤ Real.exp 1 * (1 / 4) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
        exact (div_le_iff₀ hnR).2 (by nlinarith)
      _ = Real.exp 1 / 4 := by ring
  have hpowexp : (Real.exp 1 / 4) ^ n =
      Real.exp ((n : ℝ) * Real.log (Real.exp 1 / 4)) := by
    calc
      (Real.exp 1 / 4) ^ n =
          (Real.exp (Real.log (Real.exp 1 / 4))) ^ n := by
        rw [Real.exp_log (by positivity)]
      _ = Real.exp ((n : ℝ) * Real.log (Real.exp 1 / 4)) :=
        (Real.exp_nat_mul _ _).symm
  have hlogbase : Real.log (Real.exp 1 / 4) = 1 - Real.log 4 := by
    rw [Real.log_div (Real.exp_ne_zero 1) (by norm_num : (4 : ℝ) ≠ 0), Real.log_exp]
  calc
    ‖besselJ n x‖ ≤ (r ^ n / Nat.factorial n) *
        Real.exp (r ^ 2 / ((n : ℝ) + 1)) := norm_besselJ_le_exp_div_add_one n x
    _ ≤ (Real.exp 1 * r / (n : ℝ)) ^ n * Real.exp ((n : ℝ) / 16) :=
      mul_le_mul hfac hexp (Real.exp_pos _).le (by positivity)
    _ ≤ (Real.exp 1 / 4) ^ n * Real.exp ((n : ℝ) / 16) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbase0 hbase n) (Real.exp_pos _).le
    _ = Real.exp (-besselFarTailConst * (n : ℝ)) := by
      rw [hpowexp, ← Real.exp_add]
      congr 1
      rw [hlogbase]
      dsimp [besselFarTailConst]
      ring

/-- Paper-variable form: for `t > 0` and `k ≥ 4t`, the actual Bessel value
`J_k(2t)` has the uniform exponential far tail. -/
theorem norm_besselJ_two_mul_le_far (k : ℕ) {t : ℝ} (ht : 0 < t)
    (hfar : 4 * t ≤ (k : ℝ)) :
    ‖besselJ k (2 * t)‖ ≤ Real.exp (-besselFarTailConst * (k : ℝ)) := by
  have hkR : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hfar
  have hk : k ≠ 0 := by exact_mod_cast hkR.ne'
  apply norm_besselJ_le_far k (2 * t) hk
  simpa [norm_mul, Real.norm_eq_abs, abs_of_pos ht] using hfar

end LargestTypicalDegrees
