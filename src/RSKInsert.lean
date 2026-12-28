import RSKRow

/-!
# Whole-tableau Schensted insertion and recording

The inverse in this file is a genuine algorithm.  It uses the last recording
label to find the appended row, then reverses every row bump.
-/

namespace LargestTypicalDegrees.RSK

/-- Insert into all rows.  The second component is the row whose length grows. -/
def insert (x : ℕ) : List (List ℕ) → List (List ℕ) × ℕ
  | [] => ([[x]], 0)
  | row :: rows =>
      match bump x row with
      | (new, none) => (new :: rows, 0)
      | (new, some y) =>
          let p := insert y rows
          (new :: p.1, p.2 + 1)

@[simp] theorem insert_nil (x : ℕ) : insert x [] = ([[x]], 0) := rfl

theorem insert_cons_none {x : ℕ} {row new : List ℕ} {rows : List (List ℕ)}
    (hb : bump x row = (new, none)) :
    insert x (row :: rows) = (new :: rows, 0) := by simp [insert, hb]

theorem insert_cons_some {x y : ℕ} {row new : List ℕ} {rows : List (List ℕ)}
    (hb : bump x row = (new, some y)) :
    insert x (row :: rows) = (new :: (insert y rows).1, (insert y rows).2 + 1) := by
  simp [insert, hb]

/-- Remove the last cell of row zero, or recursively undo the bump from a lower
row and then restore the row above it. -/
def uninsertAt : ℕ → List (List ℕ) → List (List ℕ) × ℕ
  | _, [] => ([], 0)
  | 0, row :: rows =>
      (if row.dropLast = [] then rows else row.dropLast :: rows, row.getLast?.getD 0)
  | r + 1, row :: rows =>
      let p := uninsertAt r rows
      let q := unbump p.2 row
      (q.1 :: p.1, q.2)

/-- Sorted rows and globally distinct entries suffice for insertion and its
inverse.  Young-diagram and column conditions are added in the bridge module. -/
def ValidRows (rows : List (List ℕ)) : Prop :=
  (∀ row ∈ rows, row.SortedLT) ∧ rows.flatten.Nodup

theorem validRows_nil : ValidRows [] := by simp [ValidRows]

theorem validRows_cons {row : List ℕ} {rows : List (List ℕ)}
    (h : ValidRows (row :: rows)) : row.SortedLT ∧ ValidRows rows := by
  refine ⟨h.1 row (by simp), ?_, ?_⟩
  · intro r hr
    exact h.1 r (by simp [hr])
  · have hn : (row ++ rows.flatten).Nodup := by simpa using h.2
    exact (List.nodup_append.mp hn).2.1

theorem not_mem_flatten_cons_of_mem_head {y : ℕ} {row : List ℕ}
    {rows : List (List ℕ)} (h : ValidRows (row :: rows)) (hy : y ∈ row) :
    y ∉ rows.flatten := by
  intro hy'
  have hn : (row ++ rows.flatten).Nodup := by simpa using h.2
  have hd := (List.nodup_append.mp hn).2.2
  exact hd y hy y hy' rfl

/-- Whole insertion adds precisely the new entry. -/
theorem perm_insert (x : ℕ) (rows : List (List ℕ)) :
    (insert x rows).1.flatten.Perm (x :: rows.flatten) := by
  induction rows generalizing x with
  | nil => simp [insert]
  | cons row rows ih =>
      cases hb : bump x row with
      | mk new opt =>
          cases opt with
          | none =>
              rw [insert_cons_none hb]
              have hp := perm_bump x row
              rw [hb] at hp
              simp only [Option.toList_none, List.append_nil] at hp
              exact hp.append_right rows.flatten
          | some y =>
              rw [insert_cons_some hb]
              have hp := perm_bump x row
              rw [hb] at hp
              simp only [Option.toList_some, List.singleton_append] at hp
              have h1 := (ih y).append_left new
              have h2 := hp.append_right rows.flatten
              have h2' : (new ++ (y :: rows.flatten)).Perm ((x :: row) ++ rows.flatten) := by
                simpa [List.append_assoc] using h2
              exact h1.trans h2' 

theorem validRows_insert {x : ℕ} {rows : List (List ℕ)}
    (hv : ValidRows rows) (hx : x ∉ rows.flatten) : ValidRows (insert x rows).1 := by
  constructor
  · induction rows generalizing x with
    | nil => simp [insert, List.sortedLT_iff_pairwise]
    | cons row rows ih =>
        rcases validRows_cons hv with ⟨hs, ht⟩
        cases hb : bump x row with
        | mk new opt =>
            cases opt with
            | none =>
                rw [insert_cons_none hb]
                intro r hr
                simp only [List.mem_cons] at hr
                rcases hr with rfl | hr
                · have hs' := sorted_bump hs (show x ∉ row by
                    intro hmem
                    apply hx
                    simp only [List.flatten_cons, List.mem_append]
                    exact Or.inl hmem)
                  rw [hb] at hs'
                  exact hs' 
                · exact ht.1 r hr
            | some y =>
                rw [insert_cons_some hb]
                have hyrow : y ∈ row := bump_some_mem_old hb
                have hy : y ∉ rows.flatten := not_mem_flatten_cons_of_mem_head hv hyrow
                intro r hr
                simp only [List.mem_cons] at hr
                rcases hr with rfl | hr
                · have hs' := sorted_bump hs (show x ∉ row by
                    intro hmem
                    apply hx
                    simp only [List.flatten_cons, List.mem_append]
                    exact Or.inl hmem)
                  rw [hb] at hs'
                  exact hs' 
                · exact (ih ht hy) r hr
  · exact (perm_insert x rows).nodup_iff.mpr (List.nodup_cons.mpr ⟨hx, hv.2⟩)

/-- Every row of a genuine Young tableau is nonempty. -/
def NonemptyRows (rows : List (List ℕ)) : Prop := ∀ row ∈ rows, row ≠ []

/-- Exact inverse of whole-tableau insertion at its recorded row. -/
theorem uninsertAt_insert {x : ℕ} {rows : List (List ℕ)}
    (hv : ValidRows rows) (hn : NonemptyRows rows) (hx : x ∉ rows.flatten) :
    uninsertAt (insert x rows).2 (insert x rows).1 = (rows, x) := by
  induction rows generalizing x with
  | nil => simp [insert, uninsertAt]
  | cons row rows ih =>
      rcases validRows_cons hv with ⟨hs, ht⟩
      cases hb : bump x row with
      | mk new opt =>
          cases opt with
          | none =>
              rw [insert_cons_none hb]
              have heq := bump_none_eq_append hb
              have hr : row ≠ [] := hn row (by simp)
              simp [uninsertAt, heq, hr]
          | some y =>
              rw [insert_cons_some hb]
              have hyrow : y ∈ row := bump_some_mem_old hb
              have hy : y ∉ rows.flatten := not_mem_flatten_cons_of_mem_head hv hyrow
              have hi := ih ht (by
                intro r hr
                exact hn r (by simp [hr])) hy
              simp only [uninsertAt]
              rw [hi]
              have hxrow : x ∉ row := by
                intro hmem
                apply hx
                simp only [List.flatten_cons, List.mem_append]
                exact Or.inl hmem
              rw [unbump_bump_some hs hxrow hb]

/-- Append a recording label at the end of a row. -/
def appendAt : ℕ → ℕ → List (List ℕ) → List (List ℕ)
  | 0, v, [] => [[v]]
  | 0, v, row :: rows => (row ++ [v]) :: rows
  | _ + 1, _, [] => []
  | r + 1, v, row :: rows => row :: appendAt r v rows

/-- First row containing a label (zero on the empty list). -/
def findRow (v : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | row :: rows => if v ∈ row then 0 else findRow v rows + 1

/-- Remove the last entry of a selected row. -/
def dropLastAt : ℕ → List (List ℕ) → List (List ℕ)
  | _, [] => []
  | 0, row :: rows => if row.dropLast = [] then rows else row.dropLast :: rows
  | r + 1, row :: rows => row :: dropLastAt r rows

theorem findRow_appendAt {v : ℕ} {rows : List (List ℕ)} {r : ℕ}
    (hr : r ≤ rows.length) (hv : v ∉ rows.flatten) :
    findRow v (appendAt r v rows) = r := by
  induction rows generalizing r with
  | nil =>
      have : r = 0 := by simpa using hr
      subst r
      simp [appendAt, findRow]
  | cons row rows ih =>
      cases r with
      | zero => simp [appendAt, findRow]
      | succ r =>
          have hvrow : v ∉ row := by
            intro hmem
            exact hv (by simp [hmem])
          have hvtail : v ∉ rows.flatten := by
            intro hmem
            exact hv (by simp [hmem])
          simp [appendAt, findRow, hvrow, ih (by simpa using hr) hvtail]

theorem dropLastAt_appendAt {v : ℕ} {rows : List (List ℕ)} {r : ℕ}
    (hn : NonemptyRows rows) (hr : r ≤ rows.length) : dropLastAt r (appendAt r v rows) = rows := by
  induction rows generalizing r with
  | nil =>
      have : r = 0 := by simpa using hr
      subst r
      simp [appendAt, dropLastAt]
  | cons row rows ih =>
      cases r with
      | zero =>
          have hr0 : row ≠ [] := hn row (by simp)
          simp [appendAt, dropLastAt, hr0]
      | succ r =>
          simp [appendAt, dropLastAt, ih (by
            intro row hrow
            exact hn row (by simp [hrow])) (by simpa using hr)]

/-- Lengths grow in exactly one row. -/
def bumpLengths : ℕ → List ℕ → List ℕ
  | 0, [] => [1]
  | 0, l :: ls => (l + 1) :: ls
  | _ + 1, [] => []
  | r + 1, l :: ls => l :: bumpLengths r ls

theorem insert_le_length (x : ℕ) (rows : List (List ℕ)) :
    (insert x rows).2 ≤ rows.length := by
  induction rows generalizing x with
  | nil => simp [insert]
  | cons row rows ih =>
      cases hb : bump x row with
      | mk new opt =>
          cases opt with
          | none => simp [insert_cons_none hb]
          | some y =>
              rw [insert_cons_some hb]
              simp only [List.length_cons]
              have := ih y
              omega

theorem map_length_appendAt (r v : ℕ) (rows : List (List ℕ)) :
    (appendAt r v rows).map List.length = bumpLengths r (rows.map List.length) := by
  induction rows generalizing r with
  | nil => cases r <;> rfl
  | cons row rows ih =>
      cases r with
      | zero => simp [appendAt, bumpLengths]
      | succ r => simp [appendAt, bumpLengths, ih]

theorem map_length_insert (x : ℕ) (rows : List (List ℕ)) :
    (insert x rows).1.map List.length = bumpLengths (insert x rows).2 (rows.map List.length) := by
  induction rows generalizing x with
  | nil => rfl
  | cons row rows ih =>
      cases hb : bump x row with
      | mk new opt =>
          cases opt with
          | none =>
              rw [insert_cons_none hb]
              have hl := length_bump_none hb
              simp [bumpLengths, hl]
          | some y =>
              rw [insert_cons_some hb]
              have hl := length_bump_some hb
              simp only [List.map_cons, bumpLengths, hl]
              rw [ih y]

theorem nonemptyRows_insert {x : ℕ} {rows : List (List ℕ)}
    (hn : NonemptyRows rows) : NonemptyRows (insert x rows).1 := by
  induction rows generalizing x with
  | nil => simp [insert, NonemptyRows]
  | cons row rows ih =>
      cases hb : bump x row with
      | mk new opt =>
          cases opt with
          | none =>
              rw [insert_cons_none hb]
              intro r hr
              simp only [List.mem_cons] at hr
              rcases hr with rfl | hr
              · rw [bump_none_eq_append hb]
                simp
              · exact hn r (by simp [hr])
          | some y =>
              rw [insert_cons_some hb]
              intro r hr
              simp only [List.mem_cons] at hr
              rcases hr with rfl | hr
              · intro heq
                have hl := length_bump_some hb
                have hr0 : row ≠ [] := hn row (by simp)
                rw [heq] at hl
                simp at hl
                exact hr0 (List.length_eq_zero_iff.mp hl.symm)
              · exact ih (by
                  intro r hr
                  exact hn r (by simp [hr])) r hr

/-- P and Q have the same sequence of row lengths. -/
def SameShape (p q : List (List ℕ)) : Prop := p.map List.length = q.map List.length

theorem sameShape_nil : SameShape [] [] := rfl

theorem sameShape_step {x t : ℕ} {p q : List (List ℕ)} (h : SameShape p q) :
    SameShape (insert x p).1 (appendAt (insert x p).2 t q) := by
  rw [SameShape, map_length_insert, map_length_appendAt, ← h]

end LargestTypicalDegrees.RSK
