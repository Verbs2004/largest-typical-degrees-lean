/-
Finite-bulk interval crossing estimate for the actual BOO Bessel kernel.
-/
import BesselKernelUniform
import EdgeRatioCrossing
import EdgeFirstTerm

set_option maxHeartbeats 800000

open scoped BigOperators Topology Real
open Finset Filter

namespace LargestTypicalDegrees

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.PoissonMean

/-- The standard `|i| < 4t` bulk cutoff. -/
noncomputable def besselBulkSet (t : ℝ) : Finset ℤ :=
  Finset.Ico (-⌈4 * t⌉₊) (⌈4 * t⌉₊)

lemma card_besselBulkSet_le {t : ℝ} (ht : 2 ≤ t) :
    ((besselBulkSet t).card : ℝ) ≤ 9 * t := by
  have ht0 : 0 < t := by linarith
  dsimp [besselBulkSet]
  rw [Int.card_Ico]
  have heq : (⌈4 * t⌉₊ : ℤ) - (-⌈4 * t⌉₊) = ((2 * ⌈4 * t⌉₊ : ℕ) : ℤ) := by
    push_cast
    ring
  rw [heq, Int.toNat_natCast]
  have hc : ((⌈4 * t⌉₊ : ℕ) : ℝ) < 4 * t + 1 := Nat.ceil_lt_add_one (by positivity)
  push_cast
  nlinarith

/-- Uniform constant in the finite-bulk crossing estimate. -/
noncomputable def besselIntervalCrossingConst : ℝ :=
  729 * besselKernelDiagonalConst + 3072 * besselKernelCrossConst

/-- **Finite-bulk BOO interval crossing bound.**  Both the interval and the
ambient set lie in `|i| < 4t`; the distance cutoff `D` is arbitrary and the
final estimate is independent of it. -/
theorem sum_besselProjection_sq_crossing_le_log {t : ℝ} (ht : 27 ≤ t)
    (a : ℤ) (h : ℕ) (hh : 1 ≤ h) (J : Finset ℤ)
    (hI : Finset.Ico a (a + (h : ℤ)) ⊆ besselBulkSet t)
    (hJ : J ⊆ besselBulkSet t) (D : ℕ)
    (hD : ∀ p ∈ crossingPairs a h J,
      (p.1 - p.2).natAbs ∈ Finset.range (D + 1)) :
    (∑ p ∈ crossingPairs a h J, besselProjection p.1 p.2 t ^ 2) ≤
      besselIntervalCrossingConst * (1 + Real.log ((h : ℝ) + 1)) := by
  let a₁ : ℝ := t ^ (1 / 3 : ℝ)
  have ht0 : 0 < t := by linarith
  have ha₁ : 1 ≤ a₁ := by
    have hu : 3 ≤ a₁ := by
      by_contra! h
      have hu3 := cube_root_rpow_cube ht0
      have hp := pow_lt_pow_left₀ h (Real.rpow_pos_of_pos ht0 _).le (by norm_num : 3 ≠ 0)
      rw [hu3] at hp
      norm_num at hp
      linarith
    linarith
  have hscale (i : ℤ) : besselEdgeScale i t = edgeDistance a₁ t i := by
    rfl
  have hpoint : ∀ p ∈ crossingPairs a h J,
      besselProjection p.1 p.2 t ^ 2 ≤
        besselKernelDiagonalConst * edgeFirstTerm a₁ t p.1 p.2 +
          besselKernelCrossConst * edgeRatioWeight a₁ t p := by
    intro p hp
    have hcross := Finset.mem_filter.mp hp
    have hi := Finset.mem_Ico.mp (Finset.mem_product.mp hcross.1).1
    have hout := hcross.2
    have hpq : p.1 ≠ p.2 := by
      intro heq
      exact hout (heq ▸ (Finset.mem_Ico.mpr hi))
    have h := besselProjection_sq_le_uniform hpq ht
    rw [hscale p.1, hscale p.2] at h
    have hfirst : besselKernelDiagonalConst /
          (t * Real.sqrt (edgeDistance a₁ t p.1 * edgeDistance a₁ t p.2)) =
        besselKernelDiagonalConst * edgeFirstTerm a₁ t p.1 p.2 := by
      unfold edgeFirstTerm
      ring
    have hsecond : besselKernelCrossConst *
          (Real.sqrt (edgeDistance a₁ t p.1 / edgeDistance a₁ t p.2) +
            Real.sqrt (edgeDistance a₁ t p.2 / edgeDistance a₁ t p.1)) /
          ((p.1 : ℝ) - (p.2 : ℝ)) ^ 2 =
        besselKernelCrossConst * edgeRatioWeight a₁ t p := by
      unfold edgeRatioWeight
      rw [intCast_natAbs_sq]
      push_cast
      ring
    rw [hfirst, hsecond] at h
    exact h
  have hIcard : ((Finset.Ico a (a + (h : ℤ))).card : ℝ) ≤ 9 * t := by
    have hc : (Finset.Ico a (a + (h : ℤ))).card ≤ (besselBulkSet t).card :=
      Finset.card_le_card hI
    have hb := card_besselBulkSet_le (by linarith : 2 ≤ t)
    have hcR : ((Finset.Ico a (a + (h : ℤ))).card : ℝ) ≤ ((besselBulkSet t).card : ℝ) := by
      exact_mod_cast hc
    exact hcR.trans hb
  have hJcard : ((J.card : ℝ)) ≤ 9 * t := by
    have hc : J.card ≤ (besselBulkSet t).card := Finset.card_le_card hJ
    have hb := card_besselBulkSet_le (by linarith : 2 ≤ t)
    have hcR : (J.card : ℝ) ≤ ((besselBulkSet t).card : ℝ) := by
      exact_mod_cast hc
    exact hcR.trans hb
  have hfirstSum : (∑ p ∈ crossingPairs a h J, edgeFirstTerm a₁ t p.1 p.2) ≤ 729 := by
    calc
      _ ≤ ∑ p ∈ (Finset.Ico a (a + (h : ℤ))) ×ˢ J,
          edgeFirstTerm a₁ t p.1 p.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro p hp hnot
        unfold edgeFirstTerm
        positivity
      _ ≤ 729 := sum_edgeFirstTerm_le_seven_two_nine ha₁ ht0 _ _ hIcard hJcard
  have hratioSum := sum_edgeRatioWeight_le_log (t := t) ha₁ a h hh J D hD
  calc
    (∑ p ∈ crossingPairs a h J, besselProjection p.1 p.2 t ^ 2) ≤
        ∑ p ∈ crossingPairs a h J,
          (besselKernelDiagonalConst * edgeFirstTerm a₁ t p.1 p.2 +
            besselKernelCrossConst * edgeRatioWeight a₁ t p) :=
      Finset.sum_le_sum hpoint
    _ = besselKernelDiagonalConst *
          (∑ p ∈ crossingPairs a h J, edgeFirstTerm a₁ t p.1 p.2) +
        besselKernelCrossConst *
          (∑ p ∈ crossingPairs a h J, edgeRatioWeight a₁ t p) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ besselKernelDiagonalConst * 729 +
        besselKernelCrossConst * (3072 * (1 + Real.log ((h : ℝ) + 1))) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hfirstSum (by
          dsimp [besselKernelDiagonalConst]
          positivity)
      · exact mul_le_mul_of_nonneg_left hratioSum (by
          dsimp [besselKernelCrossConst]
          positivity)
    _ ≤ besselIntervalCrossingConst * (1 + Real.log ((h : ℝ) + 1)) := by
      have hhR : (0 : ℝ) ≤ (h : ℝ) := by positivity
      have hlog0 : 0 ≤ Real.log ((h : ℝ) + 1) :=
        Real.log_nonneg (by linarith)
      have hlog1 : 1 ≤ 1 + Real.log ((h : ℝ) + 1) := by linarith
      dsimp [besselIntervalCrossingConst]
      have hC0 : 0 ≤ besselKernelDiagonalConst := by
        dsimp [besselKernelDiagonalConst]
        positivity
      have hC1 : 0 ≤ besselKernelCrossConst := by
        dsimp [besselKernelCrossConst]
        positivity
      have hmono := mul_le_mul_of_nonneg_left hlog1
        (mul_nonneg hC0 (by norm_num : (0 : ℝ) ≤ 729))
      nlinarith

end LargestTypicalDegrees
