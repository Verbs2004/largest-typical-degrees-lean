/-
Unconditional logarithmic summability of the positive Bessel lag correlations.
No Fourier identity or conditional input hypothesis is used.
-/
import BesselLagCorrelationBound

open scoped BigOperators Topology

namespace LargestTypicalDegrees

/-- An explicit `3/2`-power majorant for `log n / n²` at positive integers. -/
lemma log_natCast_succ_div_sq_le (h : ℕ) :
    Real.log ((h + 1 : ℕ) : ℝ) / ((h + 1 : ℕ) : ℝ) ^ 2 ≤
      2 * ((h + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  let n : ℝ := ((h + 1 : ℕ) : ℝ)
  have hn : 0 < n := by positivity
  have hlog : Real.log n ≤ n ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) := by
    simpa only [n] using Real.log_natCast_le_rpow_div (h + 1)
      (show 0 < (1 / 2 : ℝ) by norm_num)
  have hrpow : n ^ (-(3 / 2 : ℝ)) = n ^ (1 / 2 : ℝ) / n ^ 2 := by
    rw [show -(3 / 2 : ℝ) = 1 / 2 - 2 by norm_num, Real.rpow_sub hn, Real.rpow_two]
  change Real.log n / n ^ 2 ≤ 2 * n ^ (-(3 / 2 : ℝ))
  calc
    Real.log n / n ^ 2 ≤ (n ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) / n ^ 2 := by
      exact div_le_div_of_nonneg_right hlog (sq_nonneg n)
    _ = 2 * n ^ (-(3 / 2 : ℝ)) := by rw [hrpow]; ring

/-- The logarithm-over-square series at positive integers is summable. -/
lemma summable_log_natCast_succ_div_sq :
    Summable (fun h : ℕ =>
      Real.log ((h + 1 : ℕ) : ℝ) / ((h + 1 : ℕ) : ℝ) ^ 2) := by
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hp1 : Summable (fun h : ℕ => ((h + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) 1).2 hp
  apply (hp1.mul_left 2).of_nonneg_of_le
  · intro h
    apply div_nonneg
    · apply Real.log_nonneg
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le h))
    · positivity
  · intro h
    exact log_natCast_succ_div_sq_le h

/-- **Direct logarithmic summability of the Bessel lag correlations.** -/
theorem summable_besselLagCorrelation_mul_log (t : ℝ) :
    Summable (fun h : ℕ =>
      besselLagCorrelation t ((h + 1 : ℕ) : ℤ) * Real.log ((h + 1 : ℕ) : ℝ)) := by
  apply (summable_log_natCast_succ_div_sq.mul_left (4 * t ^ 2)).of_nonneg_of_le
  · intro h
    apply mul_nonneg (besselLagCorrelation_nonneg_direct t _)
    apply Real.log_nonneg
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le h))
  · intro h
    have hh : ((h + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    have hC := besselLagCorrelation_le_four_mul_div_sq hh t
    simp only [Int.cast_natCast] at hC
    have hlog : 0 ≤ Real.log ((h + 1 : ℕ) : ℝ) := by
      apply Real.log_nonneg
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le h))
    calc
      besselLagCorrelation t ((h + 1 : ℕ) : ℤ) * Real.log ((h + 1 : ℕ) : ℝ) ≤
          (4 * (t / ((h + 1 : ℕ) : ℝ)) ^ 2) * Real.log ((h + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hC hlog
      _ = (4 * t ^ 2) *
          (Real.log ((h + 1 : ℕ) : ℝ) / ((h + 1 : ℕ) : ℝ) ^ 2) := by ring

end LargestTypicalDegrees
