/-
Full finite-ambient interval crossing estimate for arbitrary integer intervals.
-/
import BesselFullCrossing

set_option maxHeartbeats 800000

open scoped BigOperators Topology Real
open Finset Filter

namespace LargestTypicalDegrees

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.PlancherelMaya
open LargestTypicalDegrees.PoissonMean

/-- Exterior constant after adding the first-coordinate exterior of an
arbitrary interval to the full bulk-subinterval estimate. -/
noncomputable def besselArbitraryExteriorConst : ℝ := 6 * farTailGeom * farTailGeom

/-- Final constant for arbitrary finite-ambient intervals. -/
noncomputable def besselArbitraryCrossingConst : ℝ :=
  besselIntervalCrossingConst + besselArbitraryExteriorConst

/-- **Full finite-ambient crossing bound for every integer interval. -/
theorem sum_besselProjection_sq_crossing_le_log_arbitrary
    {t : ℝ} (ht : 27 ≤ t) (a : ℤ) (h : ℕ) (hh : 1 ≤ h) (J : Finset ℤ) :
    (∑ p ∈ crossingPairs a h J, besselProjection p.1 p.2 t ^ 2) ≤
      besselArbitraryCrossingConst * (1 + Real.log ((h : ℝ) + 1)) := by
  let N := ⌈4 * t⌉₊
  let I := Finset.Ico a (a + (h : ℤ))
  let a' : ℤ := max a (-(N : ℤ))
  let b' : ℤ := min (a + (h : ℤ)) (N : ℤ)
  let h' : ℕ := (b' - a').toNat
  let K := J.filter (fun j => j ∉ I)
  let C := crossingPairs a h J
  let E := C.filter (fun p => p.1 ∉ besselBulkSet t)
  let B := C.filter (fun p => p.1 ∈ besselBulkSet t)
  have ht0 : 0 < t := by linarith
  have hN : 4 * t ≤ (N : ℝ) := Nat.le_ceil _
  have hNnonneg : 0 ≤ (N : ℤ) := by positivity
  have hbulk : Finset.Ico a' b' ⊆ besselBulkSet t := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    apply Finset.mem_Ico.mpr
    dsimp [a', b'] at hi'
    simp only [min_def, max_def] at hi'
    split_ifs at hi' ⊢ <;> omega
  have hsubInterval : Finset.Ico a' b' ⊆ I := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    apply Finset.mem_Ico.mpr
    dsimp [a', b'] at hi'
    simp only [min_def, max_def] at hi'
    split_ifs at hi' ⊢ <;> omega
  have hmemB : ∀ p ∈ B,
      p.1 ∈ Finset.Ico a' b' ∧ p.2 ∈ J ∧ p.2 ∉ Finset.Ico a' b' := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hc := Finset.mem_filter.mp hp'.1
    have hpI := Finset.mem_product.mp hc.1
    have hiI := Finset.mem_Ico.mp hpI.1
    have hiB := Finset.mem_Ico.mp hp'.2
    have hiIco : p.1 ∈ Finset.Ico a' b' := by
      apply Finset.mem_Ico.mpr
      dsimp [a', b']
      simp only [min_def, max_def]
      split_ifs at hiI hiB ⊢ <;> omega
    refine ⟨hiIco, hpI.2, ?_⟩
    intro hj
    have hjI : p.2 ∈ I := by
      change p.2 ∈ Finset.Ico a (a + (h : ℤ))
      apply Finset.mem_Ico.mpr
      have hj' := Finset.mem_Ico.mp hj
      dsimp [a', b'] at hj'
      simp only [min_def, max_def] at hj'
      split_ifs at hj' ⊢ <;> omega
    exact hc.2 hjI
  have hsplit : C = E ∪ B := by
    ext p
    simp only [E, B, Finset.mem_union, Finset.mem_filter]
    by_cases hi : p.1 ∈ besselBulkSet t <;> simp [hi]
  have hdisj : Disjoint E B := by
    apply Finset.disjoint_left.mpr
    intro p hpE hpB
    exact (Finset.mem_filter.mp hpE).2 (Finset.mem_filter.mp hpB).2
  have hE : (∑ p ∈ E, besselProjection p.1 p.2 t ^ 2) ≤
      2 * farTailBase N t * farTailGeom * farTailGeom := by
    let A := I.filter (fun i => i ∉ besselBulkSet t)
    have hsub : E ⊆ A ×ˢ K := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hc := Finset.mem_filter.mp hp'.1
      have hpI := Finset.mem_product.mp hc.1
      apply Finset.mem_product.mpr
      exact ⟨Finset.mem_filter.mpr ⟨hpI.1, hp'.2⟩,
        Finset.mem_filter.mpr ⟨hpI.2, hc.2⟩⟩
    calc
      (∑ p ∈ E, besselProjection p.1 p.2 t ^ 2) ≤
          ∑ p ∈ A ×ˢ K, besselProjection p.1 p.2 t ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro p hp hnot
        positivity
      _ = ∑ i ∈ A, ∑ j ∈ K, besselProjection i j t ^ 2 := by
        rw [Finset.sum_product]
      _ ≤ ∑ i ∈ A, besselDefectProbability (2 * t) i := by
        apply Finset.sum_le_sum
        intro i hi
        apply sum_besselProjection_sq_le_defect
        have hiI := (Finset.mem_filter.mp hi).1
        simp only [K, Finset.mem_filter]
        rintro ⟨hiJ, hiout⟩
        exact hiout hiI
      _ ≤ 2 * farTailBase N t * farTailGeom * farTailGeom := by
        apply sum_besselDefect_outsideBulk_le ht
        intro i hi
        exact (Finset.mem_filter.mp hi).2
  have hbase : farTailBase N t ≤ 1 := farTailBase_le_one N ht0 hN
  have hg : 0 < farTailGeom := farTailGeom_pos
  have hhR : (0 : ℝ) ≤ (h : ℝ) := by positivity
  have hlog : 0 ≤ Real.log ((h : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hC : 0 ≤ besselIntervalCrossingConst := by
    dsimp [besselIntervalCrossingConst, besselKernelDiagonalConst,
      besselKernelCrossConst]
    positivity
  by_cases hh' : 0 < h'
  · have hB : (∑ p ∈ B, besselProjection p.1 p.2 t ^ 2) ≤
        besselFullCrossingConst * (1 + Real.log ((h : ℝ) + 1)) := by
      have hab : a' + (h' : ℤ) = b' := by
        have hpos : 0 < b' - a' := by
          by_contra! hn
          have hz : h' = 0 := by
            dsimp [h']
            rw [Int.toNat_of_nonpos hn]
          omega
        dsimp [h']
        rw [Int.toNat_of_nonneg (by omega)]
        ring
      have hsub : B ⊆ crossingPairs a' h' J := by
        intro p hp
        have hpm := hmemB p hp
        rw [← hab] at hpm
        apply Finset.mem_filter.mpr
        constructor
        · apply Finset.mem_product.mpr
          exact ⟨hpm.1, hpm.2.1⟩
        · exact hpm.2.2
      have hlog' : Real.log ((h' : ℝ) + 1) ≤ Real.log ((h : ℝ) + 1) := by
        apply Real.log_le_log (by positivity)
        have hcard : (Finset.Ico a' b').card ≤ I.card := Finset.card_le_card hsubInterval
        have hcard' : h' ≤ h := by
          have hIc : I.card = h := by
            dsimp [I]
            rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
          have hsmall : (Finset.Ico a' b').card = h' := by
            rw [Int.card_Ico]
          rw [hIc, hsmall] at hcard
          exact hcard
        have hleR : (h' : ℝ) + 1 ≤ (h : ℝ) + 1 := by
          have hleNat : h' + 1 ≤ h + 1 := by omega
          exact_mod_cast hleNat
        exact hleR
      calc
        (∑ p ∈ B, besselProjection p.1 p.2 t ^ 2) ≤
            ∑ p ∈ crossingPairs a' h' J, besselProjection p.1 p.2 t ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro p hp hnot
          positivity
        _ ≤ besselFullCrossingConst * (1 + Real.log ((h' : ℝ) + 1)) :=
          sum_besselProjection_sq_crossing_le_log_of_subset_bulk ht a' h' hh' J
            (by simpa only [← hab] using hbulk)
        _ ≤ besselFullCrossingConst * (1 + Real.log ((h : ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by
            dsimp [besselFullCrossingConst, besselFullExteriorConst]
            positivity)
          linarith
    change (∑ p ∈ C, besselProjection p.1 p.2 t ^ 2) ≤ _
    rw [hsplit, Finset.sum_union hdisj]
    have hsum := add_le_add hE hB
    apply hsum.trans
    dsimp [besselArbitraryCrossingConst, besselArbitraryExteriorConst,
      besselFullCrossingConst, besselFullExteriorConst]
    nlinarith [sq_nonneg farTailGeom]
  · have hBempty : B = ∅ := by
      ext p
      simp only [Finset.notMem_empty, iff_false]
      intro hp
      have hpm := hmemB p hp
      have hle : b' ≤ a' := by
        by_contra! hlt
        have hpos : 0 < h' := by
          have hposR : (0 : ℤ) < (h' : ℤ) := by
            dsimp [h']
            rw [Int.toNat_of_nonneg (by omega)]
            linarith
          exact_mod_cast hposR
        exact hh' hpos
      have hi : p.1 ∈ Finset.Ico a' b' := hpm.1
      have hi' := Finset.mem_Ico.mp hi
      omega
    change (∑ p ∈ C, besselProjection p.1 p.2 t ^ 2) ≤ _
    rw [hsplit, Finset.sum_union hdisj, hBempty]
    simp only [Finset.sum_empty, add_zero]
    apply hE.trans
    dsimp [besselArbitraryCrossingConst, besselArbitraryExteriorConst]
    nlinarith [sq_nonneg farTailGeom]

end LargestTypicalDegrees
