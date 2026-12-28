import Discrepancy

/-!
# Counting non-Sturmian windows by their integer residual energy

Each nonzero consecutive-integer residual is at least two.  This converts a
fixed-lag residual-energy estimate directly into an upper bound on the number
of windows failing the two-value condition.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

/-- A nonzero integer rounding residual is at least two. -/
theorem two_le_roundingResidual_of_ne_zero {N : ℤ} {m : ℝ}
    (hr : roundingResidual N m ≠ 0) : 2 ≤ roundingResidual N m := by
  have hz0 : N - ⌊m⌋ ≠ 0 := by
    intro hz
    apply hr
    rw [roundingResidual_eq_zero_iff]
    omega
  have hz1 : N - ⌊m⌋ ≠ 1 := by
    intro hz
    apply hr
    rw [roundingResidual_eq_zero_iff]
    omega
  have hz : N - ⌊m⌋ ≤ -1 ∨ 2 ≤ N - ⌊m⌋ := by omega
  have hzR : (2 : ℝ) ≤ ((N - ⌊m⌋ : ℤ) : ℝ) * (((N - ⌊m⌋ : ℤ) : ℝ) - 1) := by
    rcases hz with hz | hz
    · have hz' : ((N - ⌊m⌋ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hz
      nlinarith
    · have hz' : (2 : ℝ) ≤ ((N - ⌊m⌋ : ℤ) : ℝ) := by exact_mod_cast hz
      nlinarith
  have hk : ((N : ℝ) - (⌊m⌋ : ℝ)) = ((N - ⌊m⌋ : ℤ) : ℝ) := by norm_num
  rw [roundingResidual, hk]
  exact hzR

/-- Number of windows with nonzero integer residual. -/
noncomputable def residualBadWindowCount {ι : Type*} [Fintype ι]
    (N : ι → ℤ) (m : ι → ℝ) : ℕ :=
  (Finset.univ.filter fun a => roundingResidual (N a) (m a) ≠ 0).card

/-- Twice the number of nonzero-residual windows is at most the total residual
energy. -/
theorem two_mul_residualBadWindowCount_le_sum {ι : Type*} [Fintype ι]
    (N : ι → ℤ) (m : ι → ℝ) :
    2 * (residualBadWindowCount N m : ℝ) ≤ ∑ a, roundingResidual (N a) (m a) := by
  classical
  let s := Finset.univ.filter fun a => roundingResidual (N a) (m a) ≠ 0
  have h := Finset.card_nsmul_le_sum s (fun a => roundingResidual (N a) (m a)) 2
    (fun a ha => two_le_roundingResidual_of_ne_zero (by
      have ha' := Finset.mem_filter.mp ha
      exact ha'.2))
  have hsum : (∑ a ∈ s, roundingResidual (N a) (m a)) =
      ∑ a, roundingResidual (N a) (m a) := by
    exact Finset.sum_filter_ne_zero Finset.univ
  rw [hsum, nsmul_eq_mul] at h
  change 2 * (s.card : ℝ) ≤ _
  linarith

/-- The residual bound normalized by its explicit factor two. -/
theorem residualBadWindowCount_le_sum_div_two {ι : Type*} [Fintype ι]
    (N : ι → ℤ) (m : ι → ℝ) :
    (residualBadWindowCount N m : ℝ) ≤ (∑ a, roundingResidual (N a) (m a)) / 2 := by
  have h := two_mul_residualBadWindowCount_le_sum N m
  linarith

/-- Away from integral means, residual vanishing is exactly the two-value
floor/ceiling condition. -/
theorem roundingResidual_eq_zero_iff_mem_floor_ceil_of_fract_ne_zero {N : ℤ} {m : ℝ}
    (hm : Int.fract m ≠ 0) :
    roundingResidual N m = 0 ↔ N = ⌊m⌋ ∨ N = ⌈m⌉ := by
  have hmrange : m ∉ Set.range Int.cast := by
    intro h
    exact hm (Int.fract_eq_zero_iff.mpr h)
  have hc : ⌈m⌉ = ⌊m⌋ + 1 := (Int.ceil_eq_floor_add_one_iff_notMem m).mpr hmrange
  rw [roundingResidual_eq_zero_iff, hc]

/-- Number of windows failing the two-value floor/ceiling condition. -/
noncomputable def nonTwoValueWindowCount {ι : Type*} [Fintype ι]
    (N : ι → ℤ) (m : ι → ℝ) : ℕ :=
  (Finset.univ.filter fun a => ¬(N a = ⌊m a⌋ ∨ N a = ⌈m a⌉)).card

/-- At nonintegral means the two bad-window counts coincide. -/
theorem residualBadWindowCount_eq_nonTwoValueWindowCount {ι : Type*} [Fintype ι]
    (N : ι → ℤ) (m : ι → ℝ) (hm : ∀ a, Int.fract (m a) ≠ 0) :
    residualBadWindowCount N m = nonTwoValueWindowCount N m := by
  apply congrArg Finset.card
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact not_congr (roundingResidual_eq_zero_iff_mem_floor_ceil_of_fract_ne_zero (hm a))

/-- Fixed-lag crystallization estimate: residual energy bounds the number of
windows that are not in the required two-value regime. -/
theorem two_mul_nonTwoValueWindowCount_le_sum {ι : Type*} [Fintype ι]
    (N : ι → ℤ) (m : ι → ℝ) (hm : ∀ a, Int.fract (m a) ≠ 0) :
    2 * (nonTwoValueWindowCount N m : ℝ) ≤ ∑ a, roundingResidual (N a) (m a) := by
  rw [← residualBadWindowCount_eq_nonTwoValueWindowCount N m hm]
  exact two_mul_residualBadWindowCount_le_sum N m

end LargestTypicalDegrees
