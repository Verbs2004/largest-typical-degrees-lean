/-
Finite-ambient BOO crossing bound, including both exterior orientations.
-/
import BesselIntervalCrossing
import BesselExteriorTail

set_option maxHeartbeats 800000

open scoped BigOperators Topology Real
open Finset Filter

namespace LargestTypicalDegrees

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.PlancherelMaya
open LargestTypicalDegrees.PoissonMean

/-- Defect sum over any finite set outside the `4t` bulk. -/
theorem sum_besselDefect_outsideBulk_le {t : ℝ} (ht : 27 ≤ t)
    (A : Finset ℤ) (hA : ∀ i ∈ A, i ∉ besselBulkSet t) :
    (∑ i ∈ A, besselDefectProbability (2 * t) i) ≤
      2 * farTailBase ⌈4 * t⌉₊ t * farTailGeom * farTailGeom := by
  let N := ⌈4 * t⌉₊
  have ht0 : 0 < t := by linarith
  have hN : 4 * t ≤ (N : ℝ) := Nat.le_ceil _
  have hpos : (∑ i ∈ A.filter (fun i => 0 ≤ i),
      besselDefectProbability (2 * t) i) ≤
      farTailBase N t * farTailGeom * farTailGeom := by
    have h := sum_farPositiveDefect_le N ht0 hN (A.filter (fun i => 0 ≤ i)) (by
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      have hout := hA i hi'.1
      by_contra! hn
      apply hout
      dsimp [besselBulkSet]
      apply Finset.mem_Ico.mpr
      omega)
    calc
      _ = ∑ i ∈ A.filter (fun i => 0 ≤ i), besselProjectionX i i (2 * t) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi0 := (Finset.mem_filter.mp hi).2
        rw [besselDefectProbability, if_neg (show ¬i < 0 by omega)]
      _ ≤ _ := h
  have hneg : (∑ i ∈ A.filter (fun i => ¬0 ≤ i),
      besselDefectProbability (2 * t) i) ≤
      farTailBase N t * farTailGeom * farTailGeom := by
    have h := sum_farNegativeDefect_le N ht0 hN (A.filter (fun i => ¬0 ≤ i)) (by
      intro i hi
      have hi' := Finset.mem_filter.mp hi
      have hout := hA i hi'.1
      by_contra! hn
      apply hout
      dsimp [besselBulkSet]
      apply Finset.mem_Ico.mpr
      omega)
    calc
      _ = ∑ i ∈ A.filter (fun i => ¬0 ≤ i), (1 - besselProjectionX i i (2 * t)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi0 := (Finset.mem_filter.mp hi).2
        have hi0' : i < 0 := by omega
        simp only [besselDefectProbability, if_pos hi0']
      _ ≤ _ := h
  rw [← Finset.sum_filter_add_sum_filter_not A (fun i => 0 ≤ i)
    (besselDefectProbability (2 * t))]
  exact (add_le_add hpos hneg).trans_eq (by ring)

/-- Absolute exterior constant at the standard cutoff. -/
noncomputable def besselFullExteriorConst : ℝ := 4 * farTailGeom * farTailGeom

/-- Absolute constant in the full finite-ambient crossing theorem. -/
noncomputable def besselFullCrossingConst : ℝ :=
  besselIntervalCrossingConst + besselFullExteriorConst

/-- **Full finite-ambient interval crossing bound**, for an interval already
contained in the `4t` bulk.  The ambient set is arbitrary. -/
theorem sum_besselProjection_sq_crossing_le_log_of_subset_bulk
    {t : ℝ} (ht : 27 ≤ t) (a : ℤ) (h : ℕ) (hh : 1 ≤ h) (J : Finset ℤ)
    (hI : Finset.Ico a (a + (h : ℤ)) ⊆ besselBulkSet t) :
    (∑ p ∈ crossingPairs a h J, besselProjection p.1 p.2 t ^ 2) ≤
      besselFullCrossingConst * (1 + Real.log ((h : ℝ) + 1)) := by
  let N := ⌈4 * t⌉₊
  let I := Finset.Ico a (a + (h : ℤ))
  let K := J.filter (fun j => j ∉ I)
  let C := crossingPairs a h J
  let E := C.filter (fun p => p.1 ∉ besselBulkSet t)
  let F := (C.filter (fun p => p.1 ∈ besselBulkSet t)).filter
    (fun p => p.2 ∉ besselBulkSet t)
  let B := (C.filter (fun p => p.1 ∈ besselBulkSet t)).filter
    (fun p => p.2 ∈ besselBulkSet t)
  have ht0 : 0 < t := by linarith
  have hN : 4 * t ≤ (N : ℝ) := Nat.le_ceil _
  have hsplit : C = E ∪ (F ∪ B) := by
    ext p
    simp only [E, F, B, Finset.mem_union, Finset.mem_filter]
    by_cases hi : p.1 ∈ besselBulkSet t <;> by_cases hj : p.2 ∈ besselBulkSet t <;>
      simp [hi, hj]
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
  have hF : (∑ p ∈ F, besselProjection p.1 p.2 t ^ 2) ≤
      2 * farTailBase N t * farTailGeom * farTailGeom := by
    let A := K.filter (fun j => j ∉ besselBulkSet t)
    have hsub : F ⊆ I ×ˢ A := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hc := Finset.mem_filter.mp (Finset.mem_filter.mp hp'.1).1
      have hpI := Finset.mem_product.mp hc.1
      apply Finset.mem_product.mpr
      exact ⟨hpI.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpI.2, hc.2⟩, hp'.2⟩⟩
    calc
      (∑ p ∈ F, besselProjection p.1 p.2 t ^ 2) ≤
          ∑ p ∈ I ×ˢ A, besselProjection p.1 p.2 t ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro p hp hnot
        positivity
      _ = ∑ i ∈ I, ∑ j ∈ A, besselProjection i j t ^ 2 := by
        rw [Finset.sum_product]
      _ = ∑ j ∈ A, ∑ i ∈ I, besselProjection i j t ^ 2 := by
        rw [Finset.sum_comm]
      _ = ∑ j ∈ A, ∑ i ∈ I, besselProjection j i t ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        rw [besselProjection_comm]
      _ ≤ ∑ j ∈ A, besselDefectProbability (2 * t) j := by
        apply Finset.sum_le_sum
        intro j hj
        apply sum_besselProjection_sq_le_defect
        have hjK := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        exact hjK
      _ ≤ 2 * farTailBase N t * farTailGeom * farTailGeom := by
        apply sum_besselDefect_outsideBulk_le ht
        intro j hj
        exact (Finset.mem_filter.mp hj).2
  have hB : (∑ p ∈ B, besselProjection p.1 p.2 t ^ 2) ≤
      besselIntervalCrossingConst * (1 + Real.log ((h : ℝ) + 1)) := by
    have hsub : B ⊆ crossingPairs a h (besselBulkSet t) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hc := Finset.mem_filter.mp (Finset.mem_filter.mp hp'.1).1
      have hpI := Finset.mem_product.mp hc.1
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨hpI.1, hp'.2⟩, hc.2⟩
    have hdist : ∀ p ∈ crossingPairs a h (besselBulkSet t),
        (p.1 - p.2).natAbs ∈ Finset.range (2 * N + 1) := by
      intro p hp
      have hc := Finset.mem_filter.mp hp
      have hp1 := (Finset.mem_product.mp hc.1).1
      have hp2 := (Finset.mem_product.mp hc.1).2
      have h1 := Finset.mem_Ico.mp (hI hp1)
      have h2 := Finset.mem_Ico.mp hp2
      apply Finset.mem_range.mpr
      have hd : ((p.1 - p.2).natAbs : ℤ) < 2 * (N : ℤ) := by
        by_cases hz : 0 ≤ p.1 - p.2
        · rw [Int.natAbs_of_nonneg hz]
          dsimp [N] at h1 h2 ⊢
          omega
        · have hz' : p.1 - p.2 ≤ 0 := le_of_not_ge hz
          have hnon := Int.natAbs_of_nonneg (a := -(p.1 - p.2)) (by omega)
          rw [Int.natAbs_neg] at hnon
          rw [hnon]
          dsimp [N] at h1 h2 ⊢
          omega
      have hd' : (p.1 - p.2).natAbs ≤ 2 * N := by exact_mod_cast hd.le
      omega
    calc
      (∑ p ∈ B, besselProjection p.1 p.2 t ^ 2) ≤
          ∑ p ∈ crossingPairs a h (besselBulkSet t),
            besselProjection p.1 p.2 t ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro p hp hnot
        positivity
      _ ≤ besselIntervalCrossingConst * (1 + Real.log ((h : ℝ) + 1)) :=
        sum_besselProjection_sq_crossing_le_log ht a h hh (besselBulkSet t)
          hI (by rfl) (2 * N) hdist
  change (∑ p ∈ C, besselProjection p.1 p.2 t ^ 2) ≤ _
  rw [hsplit, Finset.sum_union]
  · rw [Finset.sum_union]
    · have hsum := add_le_add hE (add_le_add hF hB)
      apply hsum.trans
      have hbase : farTailBase N t ≤ 1 := farTailBase_le_one N ht0 hN
      have hg : 0 < farTailGeom := farTailGeom_pos
      have hhR : (0 : ℝ) ≤ (h : ℝ) := by positivity
      have hlog : 0 ≤ Real.log ((h : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hC : 0 ≤ besselIntervalCrossingConst := by
        dsimp [besselIntervalCrossingConst, besselKernelDiagonalConst,
          besselKernelCrossConst]
        positivity
      dsimp [besselFullCrossingConst, besselFullExteriorConst]
      nlinarith [sq_nonneg farTailGeom]
    · apply Finset.disjoint_left.mpr
      intro p hpF hpB
      exact (Finset.mem_filter.mp hpF).2 (Finset.mem_filter.mp hpB).2
  · apply Finset.disjoint_left.mpr
    intro p hpE hpU
    have hnot := (Finset.mem_filter.mp hpE).2
    have hin : p.1 ∈ besselBulkSet t := by
      rcases Finset.mem_union.mp hpU with hpF | hpB
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hpF).1).2
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hpB).1).2
    exact hnot hin

end LargestTypicalDegrees
