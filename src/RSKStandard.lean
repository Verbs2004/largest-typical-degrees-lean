import RSKColumns
import PlancherelRSK

/-!
# List tableaux are standard Young tableaux

A `RowStandard n` packages exactly the invariants proved for RSK insertion and
recording tableaux.  This file constructs its Young diagram and its standard
Young tableau on the accepted cell-poset model.
-/

namespace LargestTypicalDegrees.RSK

open LargestTypicalDegrees
open scoped BigOperators

instance : Trans RowBelow RowBelow RowBelow where
  trans := RowBelow.trans

theorem RowBelow.getElem_lt {a b : List ℕ} (h : RowBelow a b)
    {j : ℕ} (hj : j < b.length) :
    a[j]'(hj.trans_le h.length_le) < b[j] := by
  induction j generalizing a b with
  | zero =>
      cases a with
      | nil => cases b with
        | nil => simp at hj
        | cons b bs => simp [RowBelow] at h
      | cons a as =>
          cases b with
          | nil => simp at hj
          | cons b bs => exact h.1
  | succ j ih =>
      cases a with
      | nil => cases b with
        | nil => simp at hj
        | cons b bs => simp [RowBelow] at h
      | cons a as =>
          cases b with
          | nil => simp at hj
          | cons b bs =>
              exact ih h.2 (by simpa using hj)

theorem sorted_getElem_le {row : List ℕ} (hs : row.SortedLT)
    {j l : ℕ} (hj : j < row.length) (hl : l < row.length) (hjl : j ≤ l) :
    row[j] ≤ row[l] := by
  rcases hjl.eq_or_lt with rfl | hjl
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp (List.sortedLT_iff_pairwise.mp hs)
      j l hj hl hjl).le

/-- A list-of-rows standard tableau with exactly the entries `0, ..., n-1`. -/
structure RowStandard (n : ℕ) where
  rows : List (List ℕ)
  valid : ValidRows rows
  nonempty : NonemptyRows rows
  chain : List.IsChain RowBelow rows
  entries : rows.flatten.Perm (List.range n)

namespace RowStandard

/-- Weakly decreasing row lengths. -/
theorem sortedGE_lengths {n : ℕ} (T : RowStandard n) :
    (T.rows.map List.length).SortedGE := by
  rw [List.sortedGE_iff_pairwise]
  exact T.chain.pairwise.map List.length (fun _ _ h => h.length_le)

/-- Every row length is positive. -/
theorem pos_lengths {n : ℕ} (T : RowStandard n) :
    ∀ l ∈ T.rows.map List.length, 0 < l := by
  intro l hl
  rw [List.mem_map] at hl
  rcases hl with ⟨row, hrow, rfl⟩
  have hne := T.nonempty row hrow
  exact List.length_pos_iff.mpr hne

/-- The Young diagram determined by the rows. -/
def diagram {n : ℕ} (T : RowStandard n) : YoungDiagram :=
  YoungDiagram.ofRowLens (T.rows.map List.length) T.sortedGE_lengths

@[simp] theorem card_diagram {n : ℕ} (T : RowStandard n) : T.diagram.card = n := by
  rw [diagram, LargestTypicalDegrees.card_ofRowLens T.pos_lengths]
  rw [← List.length_flatten, T.entries.length_eq]
  simp

/-- The same diagram, packaged with its accepted rank proof. -/
def diagramOf {n : ℕ} (T : RowStandard n) : YoungDiagramOf n := ⟨T.diagram, T.card_diagram⟩

/-- Row index of a cell. -/
def rowIndex {n : ℕ} (T : RowStandard n) (x : T.diagram.cells) : Fin T.rows.length :=
  ⟨x.1.1, by simpa using (YoungDiagram.mem_ofRowLens.mp x.2).1⟩

/-- Column index of a cell in its row. -/
def colIndex {n : ℕ} (T : RowStandard n) (x : T.diagram.cells) :
    Fin (T.rows.get (T.rowIndex x)).length :=
  ⟨x.1.2, by
    have h := (YoungDiagram.mem_ofRowLens.mp x.2).2
    simpa [rowIndex, List.getElem_map] using h⟩

/-- Natural-number entry in a cell. -/
def entry {n : ℕ} (T : RowStandard n) (x : T.diagram.cells) : ℕ :=
  (T.rows.get (T.rowIndex x)).get (T.colIndex x)

theorem entry_eq_getElem {n : ℕ} (T : RowStandard n) (x : T.diagram.cells) :
    T.entry x = (T.rows.get (T.rowIndex x))[x.1.2]'(T.colIndex x).2 := by
  simp [entry, List.get_eq_getElem, colIndex]

theorem entry_mem_flatten {n : ℕ} (T : RowStandard n) (x : T.diagram.cells) :
    T.entry x ∈ T.rows.flatten := by
  rw [List.mem_flatten]
  exact ⟨T.rows.get (T.rowIndex x), List.get_mem _ _, List.get_mem _ _⟩

theorem entry_lt {n : ℕ} (T : RowStandard n) (x : T.diagram.cells) : T.entry x < n := by
  have h := T.entries.mem_iff.mp (T.entry_mem_flatten x)
  exact List.mem_range.mp h

/-- Entry as an element of `Fin n`. -/
def entryFin {n : ℕ} (T : RowStandard n) (x : T.diagram.cells) : Fin n :=
  ⟨T.entry x, T.entry_lt x⟩

/-- Cell entries are injective: distinct rows are disjoint and each row is
duplicate-free. -/
theorem entry_injective {n : ℕ} (T : RowStandard n) : Function.Injective T.entry := by
  intro x y hxy
  have hflat := List.nodup_flatten.mp T.valid.2
  have hxi : x.1.1 < T.rows.length := by
    simpa using (YoungDiagram.mem_ofRowLens.mp x.2).1
  have hyi : y.1.1 < T.rows.length := by
    simpa using (YoungDiagram.mem_ofRowLens.mp y.2).1
  have hrow : T.rowIndex x = T.rowIndex y := by
    apply Fin.ext
    by_contra hne
    have hdisj := List.pairwise_iff_getElem.mp hflat.2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hd := hdisj x.1.1 y.1.1 hxi hyi hlt
      have hxmem : T.entry x ∈ T.rows.get (T.rowIndex x) := by
        exact List.get_mem _ _
      have hymem : T.entry y ∈ T.rows.get (T.rowIndex y) := by
        exact List.get_mem _ _
      exact (List.disjoint_left.mp hd) hxmem (hxy ▸ hymem)
    · have hd := hdisj y.1.1 x.1.1 hyi hxi hlt
      have hxmem : T.entry x ∈ T.rows.get (T.rowIndex x) := List.get_mem _ _
      have hymem : T.entry y ∈ T.rows.get (T.rowIndex y) := List.get_mem _ _
      exact (List.disjoint_left.mp hd) hymem (hxy.symm ▸ hxmem)
  have hri : x.1.1 = y.1.1 := congrArg Fin.val hrow
  have hlist : T.rows.get (T.rowIndex x) = T.rows.get (T.rowIndex y) :=
    congrArg (fun i => T.rows.get i) hrow
  have hxjY : x.1.2 < (T.rows.get (T.rowIndex y)).length := by
    rw [← hlist]
    exact (T.colIndex x).2
  have hxy' : (T.rows.get (T.rowIndex y))[x.1.2]'hxjY =
      (T.rows.get (T.rowIndex y))[y.1.2]'(T.colIndex y).2 := by
    calc
      _ = (T.rows.get (T.rowIndex x))[x.1.2]'(T.colIndex x).2 :=
        List.getElem_of_eq hlist.symm hxjY
      _ = T.entry x := (T.entry_eq_getElem x).symm
      _ = T.entry y := hxy
      _ = _ := T.entry_eq_getElem y
  have hn := hflat.1 _ (List.get_mem T.rows (T.rowIndex y))
  have hc : x.1.2 = y.1.2 := hn.getElem_inj_iff.mp hxy'
  apply Subtype.ext
  exact Prod.ext hri hc

/-- Every label occurs in some cell. -/
theorem entry_surjective {n : ℕ} (T : RowStandard n) :
    Function.Surjective T.entryFin := by
  intro v
  have hv : (v : ℕ) ∈ T.rows.flatten := by
    apply T.entries.mem_iff.mpr
    exact List.mem_range.mpr v.2
  rw [List.mem_flatten] at hv
  rcases hv with ⟨row, hrow, hv⟩
  rw [List.mem_iff_getElem] at hrow
  rcases hrow with ⟨i, hi, rfl⟩
  rw [List.mem_iff_getElem] at hv
  rcases hv with ⟨j, hj, hentry⟩
  let x : T.diagram.cells :=
    ⟨(i, j), YoungDiagram.mem_ofRowLens.mpr ⟨by simpa using hi,
      by simpa [List.getElem_map] using hj⟩⟩
  refine ⟨x, Fin.ext ?_⟩
  change (T.rows.get (T.rowIndex x)).get (T.colIndex x) = (v : ℕ)
  exact hentry

/-- The cell-entry bijection. -/
noncomputable def entryEquiv {n : ℕ} (T : RowStandard n) : T.diagram.cells ≃ Fin n :=
  Equiv.ofBijective T.entryFin ⟨fun x y h => T.entry_injective (congrArg Fin.val h), T.entry_surjective⟩


/-- Entries are monotone for the accepted up-left cell order. -/
theorem entry_monotone {n : ℕ} (T : RowStandard n) : Monotone T.entry := by
  intro x y hxy
  rcases hxy with ⟨hij, hjl⟩
  have hxi : x.1.1 < T.rows.length := by
    simpa using (YoungDiagram.mem_ofRowLens.mp x.2).1
  have hyi : y.1.1 < T.rows.length := by
    simpa using (YoungDiagram.mem_ofRowLens.mp y.2).1
  have hxj := (YoungDiagram.mem_ofRowLens.mp x.2).2
  have hyj := (YoungDiagram.mem_ofRowLens.mp y.2).2
  have hxj' : x.1.2 < (T.rows.get (T.rowIndex x)).length := by
    simpa [rowIndex, List.getElem_map] using hxj
  have hyj' : y.1.2 < (T.rows.get (T.rowIndex y)).length := by
    simpa [rowIndex, List.getElem_map] using hyj
  rcases hij.eq_or_lt with heq | hlt
  · have hrow : T.rowIndex x = T.rowIndex y := Fin.ext heq
    have hlist : T.rows.get (T.rowIndex x) = T.rows.get (T.rowIndex y) :=
      congrArg (fun i => T.rows.get i) hrow
    have hxjY : x.1.2 < (T.rows.get (T.rowIndex y)).length := by
      rw [← hlist]
      exact hxj'
    have hs := T.valid.1 _ (List.get_mem T.rows (T.rowIndex y))
    have hle := sorted_getElem_le hs hxjY hyj' hjl
    have hxentry : T.entry x = (T.rows.get (T.rowIndex y))[x.1.2]'hxjY := by
      calc
        T.entry x = (T.rows.get (T.rowIndex x))[x.1.2]'(T.colIndex x).2 :=
          T.entry_eq_getElem x
        _ = _ := List.getElem_of_eq hlist (T.colIndex x).2
    rw [hxentry, T.entry_eq_getElem y]
    exact hle
  · have hb : RowBelow (T.rows.get (T.rowIndex x)) (T.rows.get (T.rowIndex y)) := by
      exact List.pairwise_iff_getElem.mp T.chain.pairwise _ _ hxi hyi hlt
    have hxcol : x.1.2 < (T.rows.get (T.rowIndex y)).length := lt_of_le_of_lt hjl hyj'
    have h1 := hb.getElem_lt hxcol
    have hs := T.valid.1 _ (List.get_mem T.rows (T.rowIndex y))
    have h2 := sorted_getElem_le hs hxcol hyj' hjl
    have hle := h1.trans_le h2
    simpa [entry, List.get_eq_getElem, colIndex] using hle.le

/-- The accepted standard Young tableau constructed from a row tableau. -/
noncomputable def toStandard {n : ℕ} (T : RowStandard n) : StandardYoungTableau T.diagram where
  entry := fun x => Fin.cast T.card_diagram.symm (T.entryFin x)
  bijective := (T.entryEquiv.trans (finCongr T.card_diagram.symm)).bijective
  monotone := by
    intro x y hxy
    change T.entry x ≤ T.entry y
    exact T.entry_monotone hxy

end RowStandard

end LargestTypicalDegrees.RSK
