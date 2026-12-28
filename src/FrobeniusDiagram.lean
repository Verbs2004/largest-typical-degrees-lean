import MayaDefects
import Mathlib.Data.Finset.Sort

/-!
# Young diagrams from strict Frobenius coordinates

We construct the up-left cell set directly from strictly decreasing arm and
leg sequences.  The construction includes the usual Durfee, arm, and leg
characterizations needed for Maya defect sets.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees

/-- Strictly decreasing natural sequences have weakly increasing diagonal
shifts `r + a r`. -/
lemma strictAnti_fin_add_le {d : ℕ} {a : Fin d → ℕ} (ha : StrictAnti a)
    {i j : Fin d} (hij : i ≤ j) : j.1 + a j ≤ i.1 + a i := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
      induction j using Fin.induction generalizing i with
      | zero =>
          have hi : i = 0 := by
            apply Fin.ext
            exact Nat.eq_zero_of_le_zero hij
          subst i
          rfl
      | succ j ih =>
          by_cases hEq : i = j.succ
          · subst i
            rfl
          · have hlt : i < j.succ := lt_of_le_of_ne hij hEq
            have hle : i ≤ j.castSucc := Fin.le_castSucc_iff.mpr hlt
            have hprev := ih hle
            have hstep := ha (Fin.castSucc_lt_succ (i := j))
            simp only [Fin.val_succ, Fin.coe_castSucc] at hprev hstep ⊢
            omega

/-- Cells in the rows specified by Frobenius arms. -/
noncomputable def frobeniusArmCells {d : ℕ} (a : Fin d → ℕ) : Finset (ℕ × ℕ) :=
  Finset.univ.biUnion fun r : Fin d =>
    (Finset.range (r.1 + 1 + a r)).image (fun c => (r.1, c))

/-- Cells in the columns specified by Frobenius legs. -/
noncomputable def frobeniusLegCells {d : ℕ} (b : Fin d → ℕ) : Finset (ℕ × ℕ) :=
  Finset.univ.biUnion fun c : Fin d =>
    (Finset.range (c.1 + 1 + b c)).image (fun r => (r, c.1))

@[simp] lemma mem_frobeniusArmCells {d : ℕ} {a : Fin d → ℕ} {r c : ℕ} :
    (r, c) ∈ frobeniusArmCells a ↔ ∃ h : r < d, c < r + 1 + a ⟨r, h⟩ := by
  classical
  constructor
  · intro h
    obtain ⟨r', _, himg⟩ := Finset.mem_biUnion.mp h
    obtain ⟨c', hc', heq⟩ := Finset.mem_image.mp himg
    have hr : r'.1 = r := congrArg Prod.fst heq
    have hc : c' = c := congrArg Prod.snd heq
    subst r
    subst c
    exact ⟨r'.2, by simpa using Finset.mem_range.mp hc'⟩
  · rintro ⟨hr, hc⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨r, hr⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, rfl⟩

@[simp] lemma mem_frobeniusLegCells {d : ℕ} {b : Fin d → ℕ} {r c : ℕ} :
    (r, c) ∈ frobeniusLegCells b ↔ ∃ h : c < d, r < c + 1 + b ⟨c, h⟩ := by
  classical
  constructor
  · intro h
    obtain ⟨c', _, himg⟩ := Finset.mem_biUnion.mp h
    obtain ⟨r', hr', heq⟩ := Finset.mem_image.mp himg
    have hc : c'.1 = c := congrArg Prod.snd heq
    have hr : r' = r := congrArg Prod.fst heq
    subst r
    subst c
    exact ⟨c'.2, by simpa using Finset.mem_range.mp hr'⟩
  · rintro ⟨hc, hr⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨c, hc⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩

/-- The cell set attached to strict Frobenius arm and leg sequences. -/
noncomputable def frobeniusCells {d : ℕ} (a b : Fin d → ℕ) : Finset (ℕ × ℕ) :=
  frobeniusArmCells a ∪ frobeniusLegCells b

/-- The Young diagram with prescribed strict Frobenius coordinates. -/
noncomputable def frobeniusDiagram {d : ℕ} (a b : Fin d → ℕ)
    (ha : StrictAnti a) (hb : StrictAnti b) : YoungDiagram where
  cells := frobeniusCells a b
  isLowerSet := by
    rintro ⟨r₂, c₂⟩ ⟨r₁, c₁⟩ ⟨hr, hc⟩ hmem
    rw [Finset.mem_coe, frobeniusCells, Finset.mem_union] at hmem ⊢
    rcases hmem with hrow | hcol
    · obtain ⟨hr₂, hc₂⟩ := mem_frobeniusArmCells.mp hrow
      have hr₁ : r₁ < d := hr.trans_lt hr₂
      apply Or.inl
      apply mem_frobeniusArmCells.mpr
      refine ⟨hr₁, ?_⟩
      have hm := strictAnti_fin_add_le ha
        (i := ⟨r₁, hr₁⟩) (j := ⟨r₂, hr₂⟩) hr
      dsimp only at hm
      omega
    · obtain ⟨hc₂, hr₂⟩ := mem_frobeniusLegCells.mp hcol
      have hc₁ : c₁ < d := hc.trans_lt hc₂
      apply Or.inr
      apply mem_frobeniusLegCells.mpr
      refine ⟨hc₁, ?_⟩
      have hm := strictAnti_fin_add_le hb
        (i := ⟨c₁, hc₁⟩) (j := ⟨c₂, hc₂⟩) hc
      dsimp only at hm
      omega

@[simp] lemma mem_frobeniusDiagram {d : ℕ} {a b : Fin d → ℕ}
    {ha : StrictAnti a} {hb : StrictAnti b} {r c : ℕ} :
    (r, c) ∈ frobeniusDiagram a b ha hb ↔
      (∃ h : r < d, c < r + 1 + a ⟨r, h⟩) ∨
        ∃ h : c < d, r < c + 1 + b ⟨c, h⟩ := by
  change (r, c) ∈ frobeniusArmCells a ∪ frobeniusLegCells b ↔ _
  simp only [Finset.mem_union, mem_frobeniusArmCells, mem_frobeniusLegCells]

/-- On a row inside the Durfee range, the column cells are already contained
in the arm row. -/
lemma mem_frobeniusDiagram_of_row_lt {d : ℕ} {a b : Fin d → ℕ}
    (ha : StrictAnti a) (hb : StrictAnti b) {r : ℕ} (hr : r < d) (c : ℕ) :
    (r, c) ∈ frobeniusDiagram a b ha hb ↔ c < r + 1 + a ⟨r, hr⟩ := by
  constructor
  · intro h
    rcases mem_frobeniusDiagram.mp h with hrow | hcol
    · obtain ⟨hr', hc'⟩ := hrow
      simpa using hc'
    · obtain ⟨hc', _⟩ := hcol
      let last : Fin d := ⟨d - 1, by omega⟩
      have hm := strictAnti_fin_add_le ha
        (i := ⟨r, hr⟩) (j := last) (by
          apply Fin.le_iff_val_le_val.mpr
          dsimp [last]
          omega)
      dsimp [last] at hm
      have ha0 := Nat.zero_le (a last)
      omega
  · exact fun h => mem_frobeniusDiagram.mpr (Or.inl ⟨hr, h⟩)

/-- On a column inside the Durfee range, the arm cells are already contained
in the leg column. -/
lemma mem_frobeniusDiagram_of_col_lt {d : ℕ} {a b : Fin d → ℕ}
    (ha : StrictAnti a) (hb : StrictAnti b) {c : ℕ} (hc : c < d) (r : ℕ) :
    (r, c) ∈ frobeniusDiagram a b ha hb ↔ r < c + 1 + b ⟨c, hc⟩ := by
  constructor
  · intro h
    rcases mem_frobeniusDiagram.mp h with hrow | hcol
    · obtain ⟨hr', _⟩ := hrow
      let last : Fin d := ⟨d - 1, by omega⟩
      have hm := strictAnti_fin_add_le hb
        (i := ⟨c, hc⟩) (j := last) (by
          apply Fin.le_iff_val_le_val.mpr
          dsimp [last]
          omega)
      dsimp [last] at hm
      have hb0 := Nat.zero_le (b last)
      omega
    · obtain ⟨hc', hr'⟩ := hcol
      simpa using hr'
  · exact fun h => mem_frobeniusDiagram.mpr (Or.inr ⟨hc, h⟩)

/-- Row lengths in the Durfee range are the Frobenius arm formulas. -/
theorem rowLen_frobeniusDiagram_of_lt {d : ℕ} {a b : Fin d → ℕ}
    (ha : StrictAnti a) (hb : StrictAnti b) {r : ℕ} (hr : r < d) :
    (frobeniusDiagram a b ha hb).rowLen r = r + 1 + a ⟨r, hr⟩ := by
  let μ := frobeniusDiagram a b ha hb
  let n := r + 1 + a ⟨r, hr⟩
  apply Nat.le_antisymm
  · by_contra! hlt
    have hm : (r, n) ∈ μ := μ.mem_iff_lt_rowLen.mpr hlt
    have hc := (mem_frobeniusDiagram_of_row_lt ha hb hr n).mp hm
    exact (lt_irrefl n hc)
  · have hn : 0 < n := by dsimp [n]; omega
    have hm : (r, n - 1) ∈ μ := by
      apply (mem_frobeniusDiagram_of_row_lt ha hb hr (n - 1)).mpr
      dsimp [n]
      omega
    have hc := μ.mem_iff_lt_rowLen.mp hm
    have hle : (n - 1).succ ≤ μ.rowLen r := Nat.succ_le_of_lt hc
    simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hn] using hle

/-- Column lengths in the Durfee range are the Frobenius leg formulas. -/
theorem colLen_frobeniusDiagram_of_lt {d : ℕ} {a b : Fin d → ℕ}
    (ha : StrictAnti a) (hb : StrictAnti b) {c : ℕ} (hc : c < d) :
    (frobeniusDiagram a b ha hb).colLen c = c + 1 + b ⟨c, hc⟩ := by
  let μ := frobeniusDiagram a b ha hb
  let n := c + 1 + b ⟨c, hc⟩
  apply Nat.le_antisymm
  · by_contra! hlt
    have hm : (n, c) ∈ μ := μ.mem_iff_lt_colLen.mpr hlt
    have hr := (mem_frobeniusDiagram_of_col_lt ha hb hc n).mp hm
    exact (lt_irrefl n hr)
  · have hn : 0 < n := by dsimp [n]; omega
    have hm : (n - 1, c) ∈ μ := by
      apply (mem_frobeniusDiagram_of_col_lt ha hb hc (n - 1)).mpr
      dsimp [n]
      omega
    have hr := μ.mem_iff_lt_colLen.mp hm
    have hle : (n - 1).succ ≤ μ.colLen c := Nat.succ_le_of_lt hr
    simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hn] using hle

/-- The constructed diagram has the prescribed Durfee size. -/
theorem durfeeSize_frobeniusDiagram {d : ℕ} {a b : Fin d → ℕ}
    (ha : StrictAnti a) (hb : StrictAnti b) :
    durfeeSize (frobeniusDiagram a b ha hb) = d := by
  let μ := frobeniusDiagram a b ha hb
  have hnot : (d, d) ∉ μ := by
    intro h
    rcases mem_frobeniusDiagram.mp h with hrow | hcol
    · obtain ⟨hd, _⟩ := hrow
      exact (Nat.lt_irrefl d hd)
    · obtain ⟨hd, _⟩ := hcol
      exact (Nat.lt_irrefl d hd)
  have hle : durfeeSize μ ≤ d := Nat.find_min' _ hnot
  apply Nat.le_antisymm hle
  by_contra! hlt
  have hm : (durfeeSize μ, durfeeSize μ) ∈ μ := by
    apply (mem_frobeniusDiagram_of_row_lt ha hb hlt _).mpr
    omega
  exact notMem_durfeeSize μ hm

/-- Frobenius arms are the beta coordinates in the Durfee range. -/
theorem beta_frobeniusDiagram_of_lt {d : ℕ} {a b : Fin d → ℕ}
    (ha : StrictAnti a) (hb : StrictAnti b) {r : ℕ} (hr : r < d) :
    beta (frobeniusDiagram a b ha hb) r = (a ⟨r, hr⟩ : ℤ) := by
  rw [beta, rowLen_frobeniusDiagram_of_lt ha hb hr]
  push_cast
  ring

/-- Frobenius legs determine the gamma coordinates in the Durfee range. -/
theorem gamma_frobeniusDiagram_of_lt {d : ℕ} {a b : Fin d → ℕ}
    (ha : StrictAnti a) (hb : StrictAnti b) {c : ℕ} (hc : c < d) :
    gamma (frobeniusDiagram a b ha hb) c = -(b ⟨c, hc⟩ : ℤ) - 1 := by
  rw [gamma, colLen_frobeniusDiagram_of_lt ha hb hc]
  push_cast
  ring

end LargestTypicalDegrees
