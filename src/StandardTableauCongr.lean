import PartitionYoungDiagram

/-!
# Order-isomorphic cell posets and standard tableaux

A standard tableau is a linear extension of the cell poset.  Consequently an
order isomorphism of cell posets induces an equivalence of standard-tableau
types.  Transposition is the principal example.
-/

namespace LargestTypicalDegrees

noncomputable section

/-- Transposing cells is an order isomorphism for the up-left cell order. -/
noncomputable def transposeCellsOrderIso (μ : YoungDiagram) :
    μ.transpose.cells ≃o μ.cells := by
  let e : μ.transpose.cells ≃ μ.cells :=
    Equiv.subtypeEquiv (Equiv.prodComm ℕ ℕ) (fun a => by
      change a ∈ μ.transpose ↔ (Equiv.prodComm ℕ ℕ a) ∈ μ
      exact YoungDiagram.mem_transpose)
  exact Equiv.toOrderIso e
    (by
      intro x y hxy
      exact Prod.mk_le_mk.mpr ⟨hxy.2, hxy.1⟩)
    (by
      intro x y hxy
      exact Prod.mk_le_mk.mpr ⟨hxy.2, hxy.1⟩)

@[simp] theorem transposeCellsOrderIso_apply (μ : YoungDiagram)
    (x : μ.transpose.cells) :
    ((transposeCellsOrderIso μ x : μ.cells) : ℕ × ℕ) = x.1.swap := rfl

/-- Transposition preserves the number of cells. -/
@[simp] theorem card_transpose (μ : YoungDiagram) : μ.transpose.card = μ.card := by
  change ((Equiv.prodComm ℕ ℕ).finsetCongr μ.cells).card = μ.cells.card
  rw [Equiv.finsetCongr_apply, Finset.card_map]

/-- Transport standard tableaux along an order isomorphism of cell posets and
an equality of their cardinalities. -/
noncomputable def standardTableauCongr {μ ν : YoungDiagram}
    (e : μ.cells ≃o ν.cells) (hc : μ.card = ν.card) :
    StandardYoungTableau μ ≃ StandardYoungTableau ν where
  toFun T :=
    { entry := fun x => Fin.cast hc (T.entry (e.symm x))
      bijective := by
        let E : ν.cells ≃ Fin ν.card := (e.symm.toEquiv.trans T.toEquiv).trans (finCongr hc)
        exact E.bijective
      monotone := by
        intro x y hxy
        exact T.monotone (e.symm.le_iff_le.mpr hxy) }
  invFun T :=
    { entry := fun x => Fin.cast hc.symm (T.entry (e x))
      bijective := by
        let E : μ.cells ≃ Fin μ.card := (e.toEquiv.trans T.toEquiv).trans (finCongr hc.symm)
        exact E.bijective
      monotone := by
        intro x y hxy
        apply T.monotone
        exact e.le_iff_le.mpr hxy }
  left_inv T := by
    apply StandardYoungTableau.ext
    funext x
    apply Fin.ext
    simp
  right_inv T := by
    apply StandardYoungTableau.ext
    funext x
    apply Fin.ext
    simp

@[simp] theorem standardTableauCongr_entry {μ ν : YoungDiagram}
    (e : μ.cells ≃o ν.cells) (hc : μ.card = ν.card)
    (T : StandardYoungTableau μ) (x : ν.cells) :
    (standardTableauCongr e hc T).entry x = Fin.cast hc (T.entry (e.symm x)) := rfl

/-- Standard tableaux of a diagram and of its transpose are canonically
equivalent, by transposing every cell and retaining its label. -/
noncomputable def standardTableauTransposeEquiv (μ : YoungDiagram) :
    StandardYoungTableau μ ≃ StandardYoungTableau μ.transpose :=
  standardTableauCongr (transposeCellsOrderIso μ).symm (card_transpose μ).symm

@[simp] theorem standardTableauTransposeEquiv_entry (μ : YoungDiagram)
    (T : StandardYoungTableau μ) (x : μ.transpose.cells) :
    (standardTableauTransposeEquiv μ T).entry x =
      Fin.cast (card_transpose μ).symm
        (T.entry (transposeCellsOrderIso μ x)) := rfl

/-- Conjugate Young diagrams have equally many standard tableaux. -/
@[simp] theorem standardTableauCount_transpose (μ : YoungDiagram) :
    StandardYoungTableau.count μ.transpose = StandardYoungTableau.count μ := by
  unfold StandardYoungTableau.count
  exact Fintype.card_congr (standardTableauTransposeEquiv μ).symm

end

end LargestTypicalDegrees
