import Mathlib

/-!
# Schensted row bumping and its inverse

This file is self-contained.  Rows are strictly increasing lists of natural
numbers.  `bump` inserts at the first strictly larger entry, and `unbump`
recovers the displaced entry from the rightmost possible position.
-/

namespace LargestTypicalDegrees.RSK

/-- One Schensted row insertion.  The optional result is the displaced entry. -/
def bump (x : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([x], none)
  | y :: ys =>
      if x < y then (x :: ys, some y)
      else
        let p := bump x ys
        (y :: p.1, p.2)

@[simp] theorem bump_nil (x : ℕ) : bump x [] = ([x], none) := rfl

theorem bump_cons_of_lt {x y : ℕ} (ys : List ℕ) (h : x < y) :
    bump x (y :: ys) = (x :: ys, some y) := by simp [bump, h]

theorem bump_cons_of_not_lt {x y : ℕ} (ys : List ℕ) (h : ¬ x < y) :
    bump x (y :: ys) = (y :: (bump x ys).1, (bump x ys).2) := by
  simp [bump, h]

/-- Undo a bump when the displaced value is supplied.  The default on malformed
rows is irrelevant; `unbump_bump_some` proves the meaningful case. -/
def unbump (y : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | x :: xs =>
      if x < y ∧ ∀ z ∈ xs, y < z then (y :: xs, x)
      else
        let p := unbump y xs
        (x :: p.1, p.2)

/-- The entries after a row insertion, together with the displaced entry, are
exactly the inserted entry and the old row. -/
theorem perm_bump (x : ℕ) (row : List ℕ) :
    ((bump x row).1 ++ (bump x row).2.toList).Perm (x :: row) := by
  induction row generalizing x with
  | nil => simp [bump]
  | cons y ys ih =>
      by_cases hxy : x < y
      · simp only [bump_cons_of_lt ys hxy, Option.toList_some, List.cons_append]
        exact List.Perm.cons x (List.perm_append_singleton y ys)
      · simp only [bump_cons_of_not_lt ys hxy, List.cons_append]
        exact ((ih x).cons y).trans (List.Perm.swap x y ys)

theorem mem_bump_input (x : ℕ) (row : List ℕ) : x ∈ (bump x row).1 := by
  induction row generalizing x with
  | nil => simp [bump]
  | cons a as ih =>
      by_cases hxa : x < a
      · simp [bump_cons_of_lt as hxa]
      · simp [bump_cons_of_not_lt as hxa, ih]

theorem mem_bump_of_mem_old {x z : ℕ} {row : List ℕ} (hz : z ∈ row) :
    z ∈ (bump x row).1 ++ (bump x row).2.toList :=
  (perm_bump x row).mem_iff.mpr (by simp [hz])

theorem mem_old_or_bumped_of_mem_bump {x z : ℕ} {row : List ℕ}
    (hz : z ∈ (bump x row).1) : z = x ∨ z ∈ row := by
  have hz' : z ∈ (bump x row).1 ++ (bump x row).2.toList := by simp [hz]
  have := (perm_bump x row).mem_iff.mp hz'
  simpa only [List.mem_cons] using this

theorem mem_bump_of_mem_old_of_not_bumped {x z : ℕ} {row : List ℕ}
    (hz : z ∈ row) (hzx : z ≠ x) : z ∈ (bump x row).1 ∨ z ∈ (bump x row).2.toList := by
  have := mem_bump_of_mem_old (x := x) hz
  simpa only [List.mem_append] using this

theorem bump_some_lt {x y : ℕ} {row new : List ℕ}
    (h : bump x row = (new, some y)) : x < y := by
  induction row generalizing x new y with
  | nil => simp [bump] at h
  | cons a as ih =>
      by_cases hxa : x < a
      · rw [bump_cons_of_lt as hxa] at h
        cases h
        exact hxa
      · rw [bump_cons_of_not_lt as hxa] at h
        have hb : (bump x as).2 = some y := by
          simpa only [Prod.mk.injEq] using congrArg Prod.snd h
        cases hbv : bump x as with
        | mk newTail opt =>
          cases opt with
          | none => simp [hbv] at hb
          | some z =>
              simp [hbv] at hb
              subst z
              exact ih hbv

theorem bump_some_mem_old {x y : ℕ} {row new : List ℕ}
    (h : bump x row = (new, some y)) : y ∈ row := by
  have hp := perm_bump x row
  rw [h] at hp
  have hy : y ∈ new ++ [y] := by simp
  have hy' := hp.mem_iff.mp hy
  simp only [List.mem_cons] at hy'
  rcases hy' with hxy | hy'
  · have hxy' := bump_some_lt h
    omega
  · exact hy'

theorem bump_none_eq_append {x : ℕ} {row new : List ℕ}
    (h : bump x row = (new, none)) : new = row ++ [x] := by
  induction row generalizing x new with
  | nil => simp [bump] at h ⊢; cases h; rfl
  | cons a as ih =>
      by_cases hxa : x < a
      · rw [bump_cons_of_lt as hxa] at h
        simp at h
      · rw [bump_cons_of_not_lt as hxa] at h
        cases hb : bump x as with
        | mk newTail opt =>
          cases opt with
          | some y => simp [hb] at h
          | none =>
              simp [hb] at h
              have heq : newTail = as ++ [x] := ih hb
              cases h
              simp [heq]

theorem sorted_bump {x : ℕ} {row : List ℕ} (hs : row.SortedLT) (hx : x ∉ row) :
    (bump x row).1.SortedLT := by
  induction row generalizing x with
  | nil =>
      rw [bump_nil]
      exact List.sortedLT_iff_pairwise.mpr (by simp)
  | cons a as ih =>
      rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hs
      rcases hs with ⟨ha, hs⟩
      by_cases hxa : x < a
      · rw [bump_cons_of_lt as hxa, List.sortedLT_iff_pairwise, List.pairwise_cons]
        refine ⟨?_, hs⟩
        intro z hz
        exact hxa.trans (ha z hz)
      · rw [bump_cons_of_not_lt as hxa, List.sortedLT_iff_pairwise, List.pairwise_cons]
        have hax : a < x := by
          have hne : a ≠ x := by intro heq; subst a; exact hx (by simp)
          omega
        refine ⟨?_, ?_⟩
        · intro z hz
          rcases mem_old_or_bumped_of_mem_bump hz with rfl | hz
          · exact hax
          · exact ha z hz
        · exact List.sortedLT_iff_pairwise.mp (ih (List.sortedLT_iff_pairwise.mpr hs)
            (by intro hmem; exact hx (List.mem_cons_of_mem a hmem)))

@[simp] theorem length_bump_some {x y : ℕ} {row new : List ℕ}
    (h : bump x row = (new, some y)) : new.length = row.length := by
  have hp := perm_bump x row
  rw [h] at hp
  have hl := hp.length_eq
  simpa using hl

@[simp] theorem length_bump_none {x : ℕ} {row new : List ℕ}
    (h : bump x row = (new, none)) : new.length = row.length + 1 := by
  rw [bump_none_eq_append h]
  simp

/-- The local inverse of a bump which displaced `y`. -/
theorem unbump_bump_some {x y : ℕ} {row new : List ℕ}
    (hs : row.SortedLT) (hx : x ∉ row) (hb : bump x row = (new, some y)) :
    unbump y new = (row, x) := by
  induction row generalizing x new y with
  | nil => simp [bump] at hb
  | cons a as ih =>
      rw [List.sortedLT_iff_pairwise, List.pairwise_cons] at hs
      rcases hs with ⟨ha, hs⟩
      by_cases hxa : x < a
      · rw [bump_cons_of_lt as hxa] at hb
        cases hb
        unfold unbump
        rw [if_pos ⟨hxa, ha⟩]
      · have hax : a < x := by
          have hne : a ≠ x := by intro heq; subst a; exact hx (by simp)
          omega
        cases htail : bump x as with
        | mk newTail opt =>
          cases opt with
          | none =>
              rw [bump_cons_of_not_lt as hxa, htail] at hb
              simp at hb
          | some z =>
              rw [bump_cons_of_not_lt as hxa, htail] at hb
              simp only [Prod.mk.injEq] at hb
              rcases hb with ⟨hnew, hz⟩
              subst new
              cases hz
              have hxz : x < y := bump_some_lt htail
              have hxmem : x ∈ newTail := by
                have hm := mem_bump_input x as
                rw [htail] at hm
                exact hm
              have hnot : ¬ (a < y ∧ ∀ w ∈ newTail, y < w) := by
                intro hcond
                have := hcond.2 x hxmem
                omega
              simp only [unbump, hnot, if_false]
              rw [ih (List.sortedLT_iff_pairwise.mpr hs)
                (by intro hmem; exact hx (List.mem_cons_of_mem a hmem)) htail]

end LargestTypicalDegrees.RSK
