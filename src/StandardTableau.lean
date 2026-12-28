import YoungCorners

/-!
# Standard Young tableaux and deletion of the largest entry
-/

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

/-- A standard Young tableau is a linear extension of the cell poset. -/
structure StandardYoungTableau (μ : YoungDiagram) where
  entry : μ.cells → Fin μ.card
  bijective : Function.Bijective entry
  monotone : Monotone entry

namespace StandardYoungTableau

attribute [local instance] Classical.propDecidable

/-- The bijection underlying a standard tableau. -/
noncomputable def toEquiv {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    μ.cells ≃ Fin μ.card := Equiv.ofBijective T.entry T.bijective

theorem entry_injective {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    Function.Injective T.entry := T.bijective.1

@[ext] theorem ext {μ : YoungDiagram} {T U : StandardYoungTableau μ}
    (h : T.entry = U.entry) : T = U := by
  cases T
  cases U
  congr

/-- Finite type of standard tableaux. -/
noncomputable instance (μ : YoungDiagram) : Fintype (StandardYoungTableau μ) := by
  let f : StandardYoungTableau μ → (μ.cells → Fin μ.card) := fun T => T.entry
  have hf : Function.Injective f := by
    intro T U h
    exact ext h
  letI : Finite (StandardYoungTableau μ) := Finite.of_injective f hf
  exact Fintype.ofFinite _

/-- Number of standard Young tableaux. -/
noncomputable def count (μ : YoungDiagram) : ℕ := Fintype.card (StandardYoungTableau μ)

/-- The largest label in a nonempty diagram. -/
def lastLabel (μ : YoungDiagram) (hc : 0 < μ.card) : Fin μ.card :=
  ⟨μ.card - 1, Nat.sub_lt hc zero_lt_one⟩

/-- Forget the proof that a label is not the last one, and lower its type. -/
def dropLabel (μ : YoungDiagram) (hc : 0 < μ.card)
    (x : Fin μ.card) (hx : x ≠ lastLabel μ hc) : Fin (μ.card - 1) :=
  ⟨x.1, by
    have hx' := x.2
    have hne : x.1 ≠ μ.card - 1 := by
      intro heq
      apply hx
      apply Fin.ext
      exact heq
    omega⟩

/-- Include a smaller label, below the last one. -/
def raiseLabel (μ : YoungDiagram) (hc : 0 < μ.card)
    (x : Fin (μ.card - 1)) : Fin μ.card := ⟨x.1, by omega⟩

@[simp] theorem raiseLabel_ne_last (μ : YoungDiagram) (hc : 0 < μ.card)
    (x : Fin (μ.card - 1)) : raiseLabel μ hc x ≠ lastLabel μ hc := by
  intro h
  have hv := congrArg Fin.val h
  simp [raiseLabel, lastLabel] at hv
  omega

@[simp] theorem dropLabel_raiseLabel (μ : YoungDiagram) (hc : 0 < μ.card)
    (x : Fin (μ.card - 1)) :
    dropLabel μ hc (raiseLabel μ hc x) (raiseLabel_ne_last μ hc x) = x := by
  apply Fin.ext
  rfl

@[simp] theorem raiseLabel_dropLabel (μ : YoungDiagram) (hc : 0 < μ.card)
    (x : Fin μ.card) (hx : x ≠ lastLabel μ hc) :
    raiseLabel μ hc (dropLabel μ hc x hx) = x := by
  apply Fin.ext
  rfl

theorem raiseLabel_injective (μ : YoungDiagram) (hc : 0 < μ.card) :
    Function.Injective (raiseLabel μ hc) := by
  intro x y h
  have := congrArg Fin.val h
  exact Fin.ext this

theorem dropLabel_injective (μ : YoungDiagram) (hc : 0 < μ.card)
    {x y : Fin μ.card} (hx : x ≠ lastLabel μ hc) (hy : y ≠ lastLabel μ hc)
    (h : dropLabel μ hc x hx = dropLabel μ hc y hy) : x = y := by
  have hv := congrArg Fin.val h
  exact Fin.ext hv

/-- The cell carrying the largest label. -/
noncomputable def lastCell {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (hc : 0 < μ.card) : μ.cells := T.toEquiv.symm (lastLabel μ hc)

@[simp] theorem entry_lastCell {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (hc : 0 < μ.card) : T.entry (lastCell T hc) = lastLabel μ hc := by
  exact T.toEquiv.apply_symm_apply _

theorem label_le_last {μ : YoungDiagram} (hc : 0 < μ.card) (x : Fin μ.card) :
    x ≤ lastLabel μ hc := by
  change x.1 ≤ μ.card - 1
  have hx := x.2
  omega

/-- Any cell above the largest-labelled cell is equal to it. -/
theorem lastCell_eq_of_le {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (hc : 0 < μ.card) {x : μ.cells} (h : lastCell T hc ≤ x) :
    lastCell T hc = x := by
  apply T.entry_injective
  have hle := T.monotone h
  rw [entry_lastCell] at hle ⊢
  exact le_antisymm hle (label_le_last hc _)

theorem lastCell_row_end {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (hc : 0 < μ.card) :
    μ.rowLen (lastCell T hc).1.1 = (lastCell T hc).1.2 + 1 := by
  let c := lastCell T hc
  change μ.rowLen c.1.1 = c.1.2 + 1
  have hmem := c.2
  have hcol : c.1.2 < μ.rowLen c.1.1 := μ.mem_iff_lt_rowLen.mp hmem
  by_cases hright : c.1.2 + 1 < μ.rowLen c.1.1
  · let d : μ.cells := ⟨(c.1.1, c.1.2 + 1), μ.mem_iff_lt_rowLen.mpr hright⟩
    have hle : c ≤ d := by
      exact Prod.mk_le_mk.mpr ⟨le_rfl, by simp [d]⟩
    have heq := lastCell_eq_of_le T hc hle
    have hv := congrArg (fun x : μ.cells => x.1.2) heq
    change c.1.2 = c.1.2 + 1 at hv
    omega
  · omega

theorem lastCell_cornerRow {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (hc : 0 < μ.card) : cornerRow μ (lastCell T hc).1.1 := by
  let c := lastCell T hc
  have hmem := c.2
  by_contra hnc
  have hge : μ.rowLen c.1.1 ≤ μ.rowLen (c.1.1 + 1) := not_lt.mp hnc
  have hcol : c.1.2 < μ.rowLen c.1.1 := μ.mem_iff_lt_rowLen.mp hmem
  let d : μ.cells := ⟨(c.1.1 + 1, c.1.2),
    μ.mem_iff_lt_rowLen.mpr (by omega)⟩
  have hle : c ≤ d := by
    exact Prod.mk_le_mk.mpr ⟨by simp [d], le_rfl⟩
  have heq := lastCell_eq_of_le T hc hle
  have hv := congrArg (fun x : μ.cells => x.1.1) heq
  simp [c, d] at hv

/-- The largest-labelled cell is exactly the cell deleted by `removeCorner`. -/
theorem lastCell_val {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (hc : 0 < μ.card) :
    (lastCell T hc).1 =
      ((lastCell T hc).1.1, μ.rowLen (lastCell T hc).1.1 - 1) := by
  have h := lastCell_row_end T hc
  apply Prod.ext
  · rfl
  · dsimp
    omega

/-- Membership in the corner-deleted diagram is precisely inequality from
the largest-labelled cell. -/
theorem mem_removeCorner_iff_ne_last {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (hc : 0 < μ.card) {x : μ.cells} :
    x.1 ∈ removeCorner μ (lastCell_cornerRow T hc) ↔ x ≠ lastCell T hc := by
  rw [mem_removeCorner, ← lastCell_val T hc]
  constructor
  · intro h
    exact Subtype.coe_ne_coe.mp h.1
  · intro h
    exact ⟨Subtype.coe_ne_coe.mpr h, x.2⟩

/-- The original cell attached to a cell of the corner-deleted diagram. -/
noncomputable def cellOfRemove {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (hc : 0 < μ.card) (x : (removeCorner μ (lastCell_cornerRow T hc)).cells) : μ.cells :=
  ⟨x.1, (mem_removeCorner (lastCell_cornerRow T hc)).mp x.2 |>.2⟩

/-- Package a cell different from the largest-labelled cell as a deleted-diagram cell. -/
noncomputable def removeCellOfNe {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (hc : 0 < μ.card) (x : μ.cells) (hx : x ≠ lastCell T hc) :
    (removeCorner μ (lastCell_cornerRow T hc)).cells :=
  ⟨x.1, (mem_removeCorner_iff_ne_last T hc).mpr hx⟩

@[simp] theorem cellOfRemove_removeCellOfNe {μ : YoungDiagram}
    (T : StandardYoungTableau μ) (hc : 0 < μ.card)
    (x : μ.cells) (hx : x ≠ lastCell T hc) :
    cellOfRemove T hc (removeCellOfNe T hc x hx) = x := by
  apply Subtype.ext
  rfl

theorem cellOfRemove_ne_last {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (hc : 0 < μ.card) (x : (removeCorner μ (lastCell_cornerRow T hc)).cells) :
    cellOfRemove T hc x ≠ lastCell T hc := by
  exact (mem_removeCorner_iff_ne_last T hc).mp x.2

theorem entry_cellOfRemove_ne_last {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (hc : 0 < μ.card) (x : (removeCorner μ (lastCell_cornerRow T hc)).cells) :
    T.entry (cellOfRemove T hc x) ≠ lastLabel μ hc := by
  intro h
  apply cellOfRemove_ne_last T hc x
  apply T.entry_injective
  rw [h, entry_lastCell]

/-- Delete the largest entry and lower all remaining labels. -/
noncomputable def restrictLast {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (hc : 0 < μ.card) : StandardYoungTableau (removeCorner μ (lastCell_cornerRow T hc)) where
  entry x := Fin.cast (removeCorner_card (lastCell_cornerRow T hc)).symm
    (dropLabel μ hc (T.entry (cellOfRemove T hc x)) (entry_cellOfRemove_ne_last T hc x))
  bijective := by
    constructor
    · intro x y h
      have hdrop : dropLabel μ hc (T.entry (cellOfRemove T hc x))
          (entry_cellOfRemove_ne_last T hc x) =
          dropLabel μ hc (T.entry (cellOfRemove T hc y))
          (entry_cellOfRemove_ne_last T hc y) :=
        (Fin.cast_injective (removeCorner_card (lastCell_cornerRow T hc)).symm) h
      have hcell : cellOfRemove T hc x = cellOfRemove T hc y := by
        apply T.entry_injective
        exact dropLabel_injective μ hc (entry_cellOfRemove_ne_last T hc x)
          (entry_cellOfRemove_ne_last T hc y) hdrop
      exact Subtype.ext (congrArg (fun z : μ.cells => z.1) hcell)
    · intro y
      let y0 : Fin (μ.card - 1) := Fin.cast (removeCorner_card (lastCell_cornerRow T hc)) y
      let z := raiseLabel μ hc y0
      let a := T.toEquiv.symm z
      have ha : T.entry a = z := T.toEquiv.apply_symm_apply z
      have hane : a ≠ lastCell T hc := by
        intro heq
        have hz : z = lastLabel μ hc := by
          rw [← ha, heq, entry_lastCell]
        exact raiseLabel_ne_last μ hc y0 hz
      refine ⟨removeCellOfNe T hc a hane, ?_⟩
      apply Fin.ext
      change (dropLabel μ hc (T.entry (cellOfRemove T hc (removeCellOfNe T hc a hane)))
        (entry_cellOfRemove_ne_last T hc (removeCellOfNe T hc a hane))).1 = y.1
      simp only [cellOfRemove_removeCellOfNe, ha, dropLabel_raiseLabel]
      rfl
  monotone := by
    intro x y hxy
    change (T.entry (cellOfRemove T hc x)).1 ≤ (T.entry (cellOfRemove T hc y)).1
    exact T.monotone hxy

/-- The cell removed at a specified corner row. -/
noncomputable def cornerCell (μ : YoungDiagram) {r : ℕ} (hr : cornerRow μ r) : μ.cells :=
  ⟨(r, μ.rowLen r - 1), by
    exact μ.mem_iff_lt_rowLen.mpr (Nat.sub_lt (cornerRow_pos hr) zero_lt_one)⟩

/-- A cell other than the deleted corner, packaged in the smaller diagram. -/
noncomputable def toRemoveCorner (μ : YoungDiagram) {r : ℕ} (hr : cornerRow μ r)
    (x : μ.cells) (hx : x ≠ cornerCell μ hr) : (removeCorner μ hr).cells :=
  ⟨x.1, (mem_removeCorner hr).mpr ⟨by
    intro heq
    apply hx
    exact Subtype.ext heq, x.2⟩⟩

theorem originalOfRemove_ne_cornerCell (μ : YoungDiagram) {r : ℕ}
    (hr : cornerRow μ r) (x : (removeCorner μ hr).cells) :
    (⟨x.1, ((mem_removeCorner hr).mp x.2).2⟩ : μ.cells) ≠ cornerCell μ hr := by
  intro heq
  have hv := congrArg (fun z : μ.cells => z.1) heq
  exact ((mem_removeCorner hr).mp x.2).1 hv

/-- The deleted corner is maximal in the original cell poset. -/
theorem cornerCell_eq_of_le (μ : YoungDiagram) {r : ℕ} (hr : cornerRow μ r)
    {x : μ.cells} (h : (cornerCell μ hr).1 ≤ x.1) : cornerCell μ hr = x := by
  rcases x with ⟨⟨i, c⟩, hx⟩
  change (r, μ.rowLen r - 1) ≤ (i, c) at h
  apply Subtype.ext
  change (r, μ.rowLen r - 1) = (i, c)
  apply Prod.ext
  · have hdrop : μ.rowLen (r + 1) < μ.rowLen r := hr
    by_contra hne
    have hri : r + 1 ≤ i := by
      have hle : r ≤ i := h.1
      omega
    have hlen := μ.rowLen_anti (r + 1) i hri
    have hc : c < μ.rowLen i := μ.mem_iff_lt_rowLen.mp hx
    have hlast : μ.rowLen r - 1 ≤ c := h.2
    omega
  · have hlen : μ.rowLen i ≤ μ.rowLen r := μ.rowLen_anti r i h.1
    have hc : c < μ.rowLen i := μ.mem_iff_lt_rowLen.mp hx
    have hlast : μ.rowLen r - 1 ≤ c := h.2
    omega

/-- Entry function extending a tableau from a corner-deleted diagram. -/
noncomputable def extendEntry (μ : YoungDiagram) {r : ℕ} (hr : cornerRow μ r)
    (S : StandardYoungTableau (removeCorner μ hr)) (hc : 0 < μ.card) (x : μ.cells) :
    Fin μ.card :=
  if hx : x = cornerCell μ hr then lastLabel μ hc
  else raiseLabel μ hc (Fin.cast (removeCorner_card hr) (S.entry (toRemoveCorner μ hr x hx)))

/-- Put the largest entry at the deleted corner. -/
noncomputable def extendCorner (μ : YoungDiagram) {r : ℕ} (hr : cornerRow μ r)
    (S : StandardYoungTableau (removeCorner μ hr)) (hc : 0 < μ.card) :
    StandardYoungTableau μ where
  entry := extendEntry μ hr S hc
  bijective := by
    constructor
    · intro x y h
      by_cases hx : x = cornerCell μ hr
      · subst x
        by_cases hy : y = cornerCell μ hr
        · subst y
          rfl
        · exfalso
          have h' : lastLabel μ hc = raiseLabel μ hc
              (Fin.cast (removeCorner_card hr) (S.entry (toRemoveCorner μ hr y hy))) := by
            simpa [extendEntry, hy] using h
          exact (raiseLabel_ne_last μ hc _) h'.symm
      · by_cases hy : y = cornerCell μ hr
        · exfalso
          subst y
          have h' : raiseLabel μ hc
              (Fin.cast (removeCorner_card hr) (S.entry (toRemoveCorner μ hr x hx))) =
                lastLabel μ hc := by
            simpa [extendEntry, hx] using h
          exact (raiseLabel_ne_last μ hc _) h'
        · have h' : raiseLabel μ hc
              (Fin.cast (removeCorner_card hr) (S.entry (toRemoveCorner μ hr x hx))) =
            raiseLabel μ hc
              (Fin.cast (removeCorner_card hr) (S.entry (toRemoveCorner μ hr y hy))) := by
            simpa only [extendEntry, dif_neg hx, dif_neg hy] using h
          have hsmall := raiseLabel_injective μ hc h'
          have hentry : S.entry (toRemoveCorner μ hr x hx) =
              S.entry (toRemoveCorner μ hr y hy) :=
            (Fin.cast_injective (removeCorner_card hr)) hsmall
          have hcell := S.entry_injective hentry
          exact Subtype.ext (congrArg (fun z : (removeCorner μ hr).cells => z.1) hcell)
    · intro z
      by_cases hz : z = lastLabel μ hc
      · refine ⟨cornerCell μ hr, ?_⟩
        simp [extendEntry, hz]
      · let y : Fin (removeCorner μ hr).card :=
          Fin.cast (removeCorner_card hr).symm (dropLabel μ hc z hz)
        obtain ⟨x, hx⟩ := S.bijective.2 y
        let a : μ.cells := ⟨x.1, ((mem_removeCorner hr).mp x.2).2⟩
        have hane : a ≠ cornerCell μ hr := originalOfRemove_ne_cornerCell μ hr x
        have hxt : toRemoveCorner μ hr a hane = x := by
          apply Subtype.ext
          rfl
        refine ⟨a, ?_⟩
        simp only [extendEntry, dif_neg hane, hxt, hx]
        apply Fin.ext
        rfl
  monotone := by
    intro x y hxy
    by_cases hx : x = cornerCell μ hr
    · subst x
      have hy : cornerCell μ hr = y := cornerCell_eq_of_le μ hr hxy
      subst y
      exact le_rfl
    · by_cases hy : y = cornerCell μ hr
      · subst y
        simp only [extendEntry, dif_neg hx, dif_pos rfl]
        exact label_le_last hc _
      · simp only [extendEntry, dif_neg hx, dif_neg hy]
        change (S.entry (toRemoveCorner μ hr x hx)).1 ≤
          (S.entry (toRemoveCorner μ hr y hy)).1
        exact S.monotone hxy

@[simp] theorem lastCell_extendCorner (μ : YoungDiagram) {r : ℕ} (hr : cornerRow μ r)
    (S : StandardYoungTableau (removeCorner μ hr)) (hc : 0 < μ.card) :
    lastCell (extendCorner μ hr S hc) hc = cornerCell μ hr := by
  apply (extendCorner μ hr S hc).entry_injective
  rw [entry_lastCell]
  simp [extendCorner, extendEntry]

@[simp] theorem cornerCell_lastCell {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (hc : 0 < μ.card) : cornerCell μ (lastCell_cornerRow T hc) = lastCell T hc := by
  apply Subtype.ext
  exact (lastCell_val T hc).symm

/-- Extension undoes deletion of the largest entry. -/
@[simp] theorem extendCorner_restrictLast {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (hc : 0 < μ.card) :
    extendCorner μ (lastCell_cornerRow T hc) (restrictLast T hc) hc = T := by
  apply ext
  funext x
  by_cases hx : x = lastCell T hc
  · subst x
    change extendEntry μ (lastCell_cornerRow T hc) (restrictLast T hc) hc (lastCell T hc) = _
    rw [entry_lastCell]
    simp only [extendEntry, dif_pos (cornerCell_lastCell T hc).symm]
  · have hxc : x ≠ cornerCell μ (lastCell_cornerRow T hc) := by
      intro heq
      apply hx
      rw [heq, cornerCell_lastCell]
    have hxt : toRemoveCorner μ (lastCell_cornerRow T hc) x hxc =
        removeCellOfNe T hc x hx := by
      apply Subtype.ext
      rfl
    change extendEntry μ (lastCell_cornerRow T hc) (restrictLast T hc) hc x = T.entry x
    simp only [extendEntry, dif_neg hxc, hxt]
    apply Fin.ext
    rfl

/-- Standard tableaux on all immediate corner deletions, with rows bounded by `k`. -/
def CornerTableauSigma (μ : YoungDiagram) (k : ℕ) : Type :=
  Σ r : {r : Fin k // cornerRow μ r}, StandardYoungTableau (removeCorner μ r.property)

/-- Finite type of tableaux on all immediate corner deletions. -/
noncomputable instance (μ : YoungDiagram) (k : ℕ) : Fintype (CornerTableauSigma μ k) := by
  unfold CornerTableauSigma
  infer_instance

/-- The extension map from the corner-deletion sigma type. -/
noncomputable def extensionMap (μ : YoungDiagram) (k : ℕ) (hc : 0 < μ.card) :
    CornerTableauSigma μ k → StandardYoungTableau μ
  | ⟨r, S⟩ => extendCorner μ r.property S hc

theorem extensionMap_surjective (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 ≤ k) (hc : 0 < μ.card) :
    Function.Surjective (extensionMap μ k hc) := by
  intro T
  let r : Fin k := ⟨(lastCell T hc).1.1, by
    have hcol : (lastCell T hc).1.1 < μ.colLen (lastCell T hc).1.2 :=
      μ.mem_iff_lt_colLen.mp (lastCell T hc).2
    have hanti : μ.colLen (lastCell T hc).1.2 ≤ μ.colLen 0 :=
      μ.colLen_anti 0 (lastCell T hc).1.2 (Nat.zero_le _)
    omega⟩
  let rc : {r : Fin k // cornerRow μ r} := ⟨r, lastCell_cornerRow T hc⟩
  refine ⟨⟨rc, restrictLast T hc⟩, ?_⟩
  exact extendCorner_restrictLast T hc

theorem extensionMap_injective (μ : YoungDiagram) (k : ℕ) (hc : 0 < μ.card) :
    Function.Injective (extensionMap μ k hc) := by
  rintro ⟨r, S⟩ ⟨r', S'⟩ h
  have hcc : cornerCell μ r.property = cornerCell μ r'.property := by
    rw [← lastCell_extendCorner μ r.property S hc,
      ← lastCell_extendCorner μ r'.property S' hc]
    exact congrArg (fun T : StandardYoungTableau μ => lastCell T hc) h
  have hrr : r.1 = r'.1 := by
    apply Fin.ext
    exact congrArg (fun z : μ.cells => z.1.1) hcc
  have hr : r = r' := Subtype.ext hrr
  subst r'
  have hS : S = S' := by
    apply ext
    funext x
    let a : μ.cells := ⟨x.1, ((mem_removeCorner r.property).mp x.2).2⟩
    have hane : a ≠ cornerCell μ r.property := originalOfRemove_ne_cornerCell μ r.property x
    have hxt : toRemoveCorner μ r.property a hane = x := by
      apply Subtype.ext
      rfl
    have he := congrArg (fun T : StandardYoungTableau μ => T.entry a) h
    simp only [extensionMap, extendCorner, extendEntry, dif_neg hane, hxt] at he
    have hsmall := raiseLabel_injective μ hc he
    exact (Fin.cast_injective (removeCorner_card r.property)) hsmall
  subst hS
  rfl

/-- The branching equivalence for standard Young tableaux. -/
noncomputable def tableauEquivCornerSigma (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 ≤ k) (hc : 0 < μ.card) :
    StandardYoungTableau μ ≃ CornerTableauSigma μ k :=
  (Equiv.ofBijective (extensionMap μ k hc)
    ⟨extensionMap_injective μ k hc, extensionMap_surjective μ hk hc⟩).symm

/-- The standard-tableau branching recurrence. -/
theorem count_eq_sum_removeCorner (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 ≤ k) (hc : 0 < μ.card) :
    count μ = ∑ r : {r : Fin k // cornerRow μ r}, count (removeCorner μ r.property) := by
  unfold count
  rw [Fintype.card_congr (tableauEquivCornerSigma μ hk hc)]
  exact Fintype.card_sigma

end StandardYoungTableau

end LargestTypicalDegrees
