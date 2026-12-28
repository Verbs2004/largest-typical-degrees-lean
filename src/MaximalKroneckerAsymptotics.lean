import PartitionKronecker

/-!
# Asymptotic maximal-Kronecker reduction

The exact maximal bounds are combined here with the paper's maximal-degree
error scale and the Hardy--Ramanujan logarithmic partition asymptotic.  The
conclusion is written as explicit eventual upper and lower bounds, including
the arbitrary `ε > 0` in the `o(√n)` term.
-/

namespace LargestTypicalDegrees

open scoped BigOperators Nat Classical Topology
open Finset Filter Asymptotics

/-- The error scale in the paper's global maximal-degree theorem. -/
noncomputable def paperMaxDegreeError (n : ℕ) : ℝ :=
  (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log (n : ℝ)

/-- The maximal-degree error scale is eventually nonnegative. -/
theorem eventually_paperMaxDegreeError_nonneg :
    ∀ᶠ n in atTop, 0 ≤ paperMaxDegreeError n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.log_nonneg hnreal)

/-- In particular, the maximal-degree error is `o(√n)`.  The proof uses the
standard `log x = o(x^(1/10))` estimate and `1/3 + 1/10 < 1/2`. -/
theorem isLittleO_paperMaxDegreeError_sqrt :
    paperMaxDegreeError =o[atTop] (fun n : ℕ => Real.sqrt (n : ℝ)) := by
  have hlog : (fun n : ℕ => Real.log (n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 10)) := by
    have h := (_root_.isLittleO_log_rpow_atTop (r := (1 : ℝ) / 10) (by norm_num)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def] using h
  have hpow : (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3)) := isBigO_refl _ _
  have hmul := hpow.mul_isLittleO hlog
  have hmul' : paperMaxDegreeError =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((13 : ℝ) / 30)) := by
    apply hmul.congr' (EventuallyEq.refl _ _)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [← Real.rpow_add hnreal]
    norm_num
  apply hmul'.trans_isBigO
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  simpa only [Real.sqrt_eq_rpow] using
    Real.rpow_le_rpow_of_exponent_le hnreal (by norm_num : (13 : ℝ) / 30 ≤ 1 / 2)

namespace PartitionRealCharacterTable

variable (D : ∀ n, PartitionRealCharacterTable n)

local instance instFintypeIndexMaximalKroneckerAsymptotics (n : ℕ) :
    Fintype (D n).table.Index := (D n).table.fintypeIndex

/-- **Maximal-Kronecker asymptotic reduction.**  The maximal-degree estimate
with error `O(n^(1/3) log n)` and the Hardy--Ramanujan logarithmic partition
asymptotic imply exactly the two bounds in part (1) of the paper's Kronecker
theorem. -/
theorem maximal_kronecker_asymptotic_of_inputs {d : ℝ}
    (hM : (fun n : ℕ => Real.log ((D n).table.maxDegree : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ)) =O[atTop]
        paperMaxDegreeError)
    (hP : (fun n : ℕ => Real.log (partitionCount n : ℝ) -
      (Real.pi * Real.sqrt (2 / 3)) * Real.sqrt (n : ℝ)) =o[atTop]
        (fun n : ℕ => Real.sqrt (n : ℝ))) :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log ((D n).table.maxCoeff : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) - d * Real.sqrt (n : ℝ) +
          C * paperMaxDegreeError n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) -
          (2 * d + Real.pi / Real.sqrt 6) * Real.sqrt (n : ℝ) - ε * Real.sqrt (n : ℝ) ≤
        Real.log ((D n).table.maxCoeff : ℝ)) := by
  have hMsmall := hM.trans_isLittleO isLittleO_paperMaxDegreeError_sqrt
  constructor
  · obtain ⟨C, hC⟩ := hM.bound
    refine ⟨C, ?_⟩
    filter_upwards [hC, eventually_paperMaxDegreeError_nonneg] with n hnC hnE
    have hcomp := (D n).maximal_upper_error_comparison d
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnE] at hnC
    have hself := le_abs_self (Real.log ((D n).table.maxDegree : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ))
    linarith
  · intro ε hε
    have hMbound := hMsmall.bound (show 0 < ε / 4 by positivity)
    have hPbound := hP.bound hε
    filter_upwards [hMbound, hPbound] with n hnM hnP
    have hcomp := (D n).maximal_lower_error_comparison d
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hnM hnP
    have hMneg := neg_abs_le (Real.log ((D n).table.maxDegree : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ))
    have hPpos := le_abs_self (Real.log (partitionCount n : ℝ) -
      (Real.pi * Real.sqrt (2 / 3)) * Real.sqrt (n : ℝ))
    linarith

end PartitionRealCharacterTable

end LargestTypicalDegrees
