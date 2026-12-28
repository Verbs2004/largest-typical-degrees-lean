import Maya

/-!
# Exact hook counts in Maya coordinates

This module counts boxes of a prescribed hook length by the corresponding
particle--hole inversions.  It is a finite counting component for the local
hook-count statement; it does not assume any asymptotic input.
-/

noncomputable section

open Set Function Finset
open scoped BigOperators

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

/-- The number of boxes of hook length `k`, written as a finite sum of
indicators over the cells of the diagram. -/
def hookCount (μ : YoungDiagram) (k : ℕ) : ℕ :=
  ∑ rc : μ.cells, if hookLength μ rc.1.1 rc.1.2 = k then 1 else 0

/-- The finite set of Maya inversions of prescribed hook length. -/
def mayaHookPairs (μ : YoungDiagram) (k : ℕ) : Finset (ℤ × ℤ) :=
  (inversionFinset μ μ.card).filter fun p => (p.1 - p.2).toNat = k

@[simp] theorem mem_mayaHookPairs {μ : YoungDiagram} {k : ℕ} {p : ℤ × ℤ} :
    p ∈ mayaHookPairs μ k ↔
      p ∈ inversionFinset μ μ.card ∧ (p.1 - p.2).toNat = k := by
  classical simp [mayaHookPairs]

/-- Boxes of hook length `k` are in exact bijection with particle--hole
inversions at integer distance `k`. -/
theorem hookCount_eq_card_mayaHookPairs (μ : YoungDiagram) (k : ℕ) :
    hookCount μ k = (mayaHookPairs μ k).card := by
  classical
  calc
    hookCount μ k = ∑ p : MayaPair μ, if mayaPairDistance p = k then 1 else 0 :=
      sum_cells_eq_sum_mayaPairs μ (fun h => if h = k then 1 else 0)
    _ = ∑ p ∈ inversionFinset μ μ.card, if (p.1 - p.2).toNat = k then 1 else 0 :=
      sum_mayaPairs_eq_inversionFinset μ (fun h => if h = k then 1 else 0)
    _ = (mayaHookPairs μ k).card := by
      simp [mayaHookPairs]

/-- Expanded finite-box formula for the number of hooks of length `k`. -/
theorem hookCount_eq_mayaBox (μ : YoungDiagram) (k : ℕ) :
    hookCount μ k =
      ∑ i ∈ siteBox μ.card, ∑ j ∈ siteBox μ.card,
        if j < i ∧ particle μ i ∧ hole μ j ∧ (i - j).toNat = k then 1 else 0 := by
  classical
  rw [hookCount, sum_cells_eq_mayaBox μ (fun h => if h = k then 1 else 0)]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j < i ∧ particle μ i ∧ hole μ j
  · simp [h]
  · have h' : ¬(j < i ∧ particle μ i ∧ hole μ j ∧ (i - j).toNat = k) := by
      intro hc
      exact h ⟨hc.1, hc.2.1, hc.2.2.1⟩
    simp [h, h']

end LargestTypicalDegrees
