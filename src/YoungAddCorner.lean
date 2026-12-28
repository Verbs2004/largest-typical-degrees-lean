import YoungCorners

/-!
# Adding a corner to a Young diagram

Corner addition is the inverse of corner deletion.  The shifted-node update and
the inverse laws are included so that branching identities can be reindexed
without identifying partitions merely by cardinality.
-/

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

attribute [local instance] Classical.propDecidable

/-- A row at which a new last cell can be added while preserving decreasing
row lengths.  Row zero is always addable. -/
def addableRow (μ : YoungDiagram) (r : ℕ) : Prop :=
  r = 0 ∨ μ.rowLen r < μ.rowLen (r - 1)

/-- Add the cell at the end of an addable row. -/
def addCorner (μ : YoungDiagram) {r : ℕ} (hr : addableRow μ r) : YoungDiagram where
  cells := insert (r, μ.rowLen r) μ.cells
  isLowerSet := by
    rintro ⟨r', c'⟩ ⟨i, c⟩ hab hb
    simp only [Finset.mem_coe, Finset.mem_insert] at hb ⊢
    rcases hb with heq | hb
    · cases heq
      by_cases hir : i = r
      · subst i
        by_cases hcc : c = μ.rowLen r
        · exact Or.inl (Prod.ext rfl hcc)
        · refine Or.inr (μ.mem_iff_lt_rowLen.mpr ?_)
          have hc := hab.2
          omega
      · refine Or.inr (μ.mem_iff_lt_rowLen.mpr ?_)
        have hrlt : i < r := by
          have hle := hab.1
          omega
        have hr0 : r ≠ 0 := by omega
        have hadd : μ.rowLen r < μ.rowLen (r - 1) := hr.resolve_left hr0
        have hanti : μ.rowLen (r - 1) ≤ μ.rowLen i :=
          μ.rowLen_anti i (r - 1) (by omega)
        have hc := hab.2
        omega
    · exact Or.inr (μ.isLowerSet hab hb)

@[simp] theorem mem_addCorner {μ : YoungDiagram} {r : ℕ}
    (hr : addableRow μ r) {x : ℕ × ℕ} :
    x ∈ addCorner μ hr ↔ x = (r, μ.rowLen r) ∨ x ∈ μ := by
  exact Finset.mem_insert

@[simp] theorem addedCell_not_mem (μ : YoungDiagram) {r : ℕ} (hr : addableRow μ r) :
    (r, μ.rowLen r) ∉ μ := by
  rw [μ.mem_iff_lt_rowLen]
  exact lt_irrefl _

private theorem rowLen_eq_of_mem_iff' (μ : YoungDiagram) (i n : ℕ)
    (h : ∀ c, (i, c) ∈ μ ↔ c < n) : μ.rowLen i = n := by
  have hr : Finset.range (μ.rowLen i) = Finset.range n := by
    ext c
    simp only [Finset.mem_range]
    rw [← μ.mem_iff_lt_rowLen, h]
  rw [μ.rowLen_eq_card, μ.row_eq_prod, hr]
  simp

@[simp] theorem addCorner_rowLen_self {μ : YoungDiagram} {r : ℕ}
    (hr : addableRow μ r) :
    (addCorner μ hr).rowLen r = μ.rowLen r + 1 := by
  apply rowLen_eq_of_mem_iff'
  intro c
  rw [mem_addCorner, μ.mem_iff_lt_rowLen]
  constructor
  · rintro (heq | hc)
    · have hv := congrArg Prod.snd heq
      simp only at hv
      omega
    · omega
  · intro hc
    by_cases heq : c = μ.rowLen r
    · exact Or.inl (Prod.ext rfl heq)
    · exact Or.inr (by omega)

@[simp] theorem addCorner_rowLen_of_ne {μ : YoungDiagram} {r i : ℕ}
    (hr : addableRow μ r) (hi : i ≠ r) :
    (addCorner μ hr).rowLen i = μ.rowLen i := by
  apply rowLen_eq_of_mem_iff'
  intro c
  rw [mem_addCorner, μ.mem_iff_lt_rowLen]
  constructor
  · rintro (heq | hc)
    · have hv := congrArg Prod.fst heq
      simp only at hv
      exact (hi hv).elim
    · exact hc
  · exact Or.inr

@[simp] theorem addCorner_card {μ : YoungDiagram} {r : ℕ} (hr : addableRow μ r) :
    (addCorner μ hr).card = μ.card + 1 := by
  change (insert (r, μ.rowLen r) μ.cells).card = μ.card + 1
  rw [Finset.card_insert_of_notMem (addedCell_not_mem μ hr)]

/-- The shifted nodes of an added-corner diagram are a forward update. -/
theorem nodes_update_addCorner (μ : YoungDiagram) {k r : ℕ}
    (hrk : r < k) (hr : addableRow μ r) :
    Function.update (nodes μ k) ⟨r, hrk⟩ (nodes μ k ⟨r, hrk⟩ + 1) =
      nodes (addCorner μ hr) k := by
  funext i
  by_cases hi : i = ⟨r, hrk⟩
  · subst i
    simp only [Function.update_self, nodes, addCorner_rowLen_self, shiftedRow]
    omega
  · have hi' : (i : ℕ) ≠ r := by
      intro heq
      apply hi
      apply Fin.ext
      exact heq
    simp only [Function.update_of_ne hi, nodes, shiftedRow]
    rw [addCorner_rowLen_of_ne hr hi']

/-- The newly lengthened row is a removable corner. -/
theorem cornerRow_addCorner (μ : YoungDiagram) {r : ℕ} (hr : addableRow μ r) :
    cornerRow (addCorner μ hr) r := by
  rw [cornerRow, addCorner_rowLen_of_ne hr (by omega : r + 1 ≠ r),
    addCorner_rowLen_self]
  have ha := μ.rowLen_anti r (r + 1) (Nat.le_succ r)
  omega

/-- Deleting the cell just added recovers the original diagram. -/
@[simp] theorem removeCorner_addCorner (μ : YoungDiagram) {r : ℕ}
    (hr : addableRow μ r) :
    removeCorner (addCorner μ hr) (cornerRow_addCorner μ hr) = μ := by
  apply YoungDiagram.ext
  change (removeCorner (addCorner μ hr) (cornerRow_addCorner μ hr)).cells = μ.cells
  ext x
  change x ∈ removeCorner (addCorner μ hr) (cornerRow_addCorner μ hr) ↔ x ∈ μ
  simp only [mem_removeCorner, addCorner_rowLen_self, Nat.add_sub_cancel,
    mem_addCorner]
  constructor
  · rintro ⟨hne, heq | hx⟩
    · exact (hne heq).elim
    · exact hx
  · intro hx
    refine ⟨?_, Or.inr hx⟩
    intro heq
    subst x
    exact addedCell_not_mem μ hr hx

/-- The row of a removable corner becomes addable after deleting it. -/
theorem addableRow_removeCorner (μ : YoungDiagram) {r : ℕ}
    (hr : cornerRow μ r) : addableRow (removeCorner μ hr) r := by
  by_cases hr0 : r = 0
  · exact Or.inl hr0
  · refine Or.inr ?_
    rw [removeCorner_rowLen_self, removeCorner_rowLen_of_ne hr (by omega)]
    have ha := μ.rowLen_anti (r - 1) r (by omega)
    have hp := cornerRow_pos hr
    omega

/-- Adding back a deleted corner recovers the original diagram. -/
@[simp] theorem addCorner_removeCorner (μ : YoungDiagram) {r : ℕ}
    (hr : cornerRow μ r) :
    addCorner (removeCorner μ hr) (addableRow_removeCorner μ hr) = μ := by
  apply YoungDiagram.ext
  have hm : (r, μ.rowLen r - 1) ∈ μ :=
    μ.mem_iff_lt_rowLen.mpr (Nat.sub_lt (cornerRow_pos hr) zero_lt_one)
  change insert (r, (removeCorner μ hr).rowLen r) (removeCorner μ hr).cells = μ.cells
  rw [removeCorner_rowLen_self]
  exact Finset.insert_erase hm

end LargestTypicalDegrees
