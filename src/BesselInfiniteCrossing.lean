/-
Bilateral infinite interval crossing estimate for the BOO Bessel kernel.
-/
import BesselArbitraryCrossing

set_option maxHeartbeats 800000

open scoped BigOperators Topology Real
open Finset Filter

namespace LargestTypicalDegrees

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.PoissonMean

/-- The bilateral crossing sum over an arbitrary finite interval. -/
theorem tsum_besselProjection_sq_crossing_le_log {t : ℝ} (ht : 27 ≤ t)
    (a : ℤ) (h : ℕ) (hh : 1 ≤ h) :
    (∑' p : ℤ × ℤ, if p.1 ∈ Finset.Ico a (a + (h : ℤ)) ∧
        p.2 ∉ Finset.Ico a (a + (h : ℤ)) then
      besselProjection p.1 p.2 t ^ 2 else 0) ≤
      besselArbitraryCrossingConst * (1 + Real.log ((h : ℝ) + 1)) := by
  let I := Finset.Ico a (a + (h : ℤ))
  let rowFn : ℤ × ℤ → ℝ := fun p =>
    if p.1 ∈ I then besselProjection p.1 p.2 t ^ 2 else 0
  let crossFn : ℤ × ℤ → ℝ := fun p =>
    if p.1 ∈ I ∧ p.2 ∉ I then besselProjection p.1 p.2 t ^ 2 else 0
  have hrow : Summable rowFn := by
    apply (summable_prod_of_nonneg (fun p => by
      dsimp [rowFn]
      split_ifs <;> positivity)).2
    constructor
    · intro i
      by_cases hi : i ∈ I
      · simpa only [rowFn, if_pos hi] using summable_besselProjection_sq i t
      · simp [rowFn, hi]
    · have hsum : (fun i => ∑' j, rowFn (i, j)) =
          (fun i => if i ∈ I then besselProjection i i t else 0) := by
        funext i
        by_cases hi : i ∈ I
        · simp only [rowFn, if_pos hi]
          exact (besselProjection_diag_eq_tsum_sq i t).symm
        · simp [rowFn, hi]
      rw [hsum]
      apply summable_of_finite_support
      apply I.finite_toSet.subset
      intro i hi
      by_cases hiI : i ∈ I
      · exact hiI
      · exfalso
        apply hi
        simp [hiI]
  have hcross : Summable crossFn := by
    apply Summable.of_nonneg_of_le (g := crossFn) (f := rowFn)
    · intro p
      dsimp [crossFn]
      split_ifs <;> positivity
    · intro p
      dsimp [crossFn, rowFn]
      by_cases hi : p.1 ∈ I ∧ p.2 ∉ I
      · simp [hi]
      · simp only [hi, if_false]
        split_ifs <;> positivity
    · exact hrow
  have hC : 0 ≤ besselArbitraryCrossingConst := by
    have hiC : 0 ≤ besselIntervalCrossingConst := by
      dsimp [besselIntervalCrossingConst, besselKernelDiagonalConst,
        besselKernelCrossConst]
      positivity
    have hg : 0 < farTailGeom := farTailGeom_pos
    dsimp [besselArbitraryCrossingConst, besselArbitraryExteriorConst]
    positivity
  have hhR : (0 : ℝ) ≤ (h : ℝ) := by positivity
  have hlog : 0 ≤ Real.log ((h : ℝ) + 1) := Real.log_nonneg (by linarith)
  apply tsum_le_of_sum_le' (a₂ := besselArbitraryCrossingConst *
    (1 + Real.log ((h : ℝ) + 1))) (by positivity)
  intro S
  let J := S.image Prod.snd
  have hsub : S.filter (fun p => p.1 ∈ I ∧ p.2 ∉ I) ⊆ crossingPairs a h J := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hc := hp'.2
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_product.mpr
      exact ⟨hc.1, Finset.mem_image.mpr ⟨p, hp'.1, rfl⟩⟩
    · exact hc.2
  change (∑ p ∈ S, crossFn p) ≤ _
  calc
    (∑ p ∈ S, crossFn p) =
        ∑ p ∈ S.filter (fun p => p.1 ∈ I ∧ p.2 ∉ I),
          besselProjection p.1 p.2 t ^ 2 := by
      rw [Finset.sum_filter]
    _ ≤ ∑ p ∈ crossingPairs a h J, besselProjection p.1 p.2 t ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp hnot
      positivity
    _ ≤ besselArbitraryCrossingConst * (1 + Real.log ((h : ℝ) + 1)) :=
      sum_besselProjection_sq_crossing_le_log_arbitrary ht a h hh J

end LargestTypicalDegrees
