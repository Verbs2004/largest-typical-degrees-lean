import SpechtRankOne
import ExtremeTableaux

/-!
# The trivial and sign Specht modules

The one-row and one-column shapes are treated directly inside the classical
polytabloid construction.  Their Specht representations are proved equivalent
to the actual trivial and sign representations, respectively.
-/

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The one-row diagram of rank `n`. -/
abbrev trivialShape (n : ℕ) : YoungDiagram :=
  (partitionYoungDiagramEquiv n (Nat.Partition.indiscrete n)).1

/-- The one-column diagram of rank `n`. -/
abbrev signShape (n : ℕ) : YoungDiagram :=
  (partitionYoungDiagramEquiv n (onesPartition n)).1

@[simp] theorem card_trivialShape (n : ℕ) : (trivialShape n).card = n :=
  partitionYoungDiagramEquiv_apply_card _

@[simp] theorem card_signShape (n : ℕ) : (signShape n).card = n :=
  partitionYoungDiagramEquiv_apply_card _

@[simp] theorem mem_trivialShape {n i j : ℕ} :
    (i, j) ∈ trivialShape n ↔ i = 0 ∧ j < n :=
  mem_indiscrete_partition_diagram

@[simp] theorem mem_signShape {n i j : ℕ} :
    (i, j) ∈ signShape n ↔ j = 0 ∧ i < n := by
  rw [signShape, diagram_onesPartition, YoungDiagram.mem_transpose,
    mem_indiscrete_partition_diagram]
  rfl

/-- All labels of a one-row filling lie in its unique nonempty row. -/
theorem sliceLabels_trivialShape {n : ℕ} (T : YoungTableau (trivialShape n)) (r : ℕ) :
    sliceLabels (trivialShape n) Prod.fst T r =
      if r = 0 then Finset.univ else ∅ := by
  ext y
  by_cases hr : r = 0
  · subst r
    rw [if_pos rfl]
    simp only [mem_sliceLabels, Finset.mem_univ, iff_true]
    let x := T.toEquiv.symm y
    exact ⟨x, (mem_trivialShape.mp x.2).1, T.toEquiv.apply_symm_apply y⟩
  · rw [if_neg hr]
    simp only [mem_sliceLabels, Finset.notMem_empty, iff_false]
    rintro ⟨x, hxr, _⟩
    exact hr (hxr.symm.trans (mem_trivialShape.mp x.2).1)

/-- All labels of a one-column filling lie in its unique nonempty column. -/
theorem sliceLabels_signShape {n : ℕ} (T : YoungTableau (signShape n)) (r : ℕ) :
    sliceLabels (signShape n) Prod.snd T r =
      if r = 0 then Finset.univ else ∅ := by
  ext y
  by_cases hr : r = 0
  · subst r
    rw [if_pos rfl]
    simp only [mem_sliceLabels, Finset.mem_univ, iff_true]
    let x := T.toEquiv.symm y
    exact ⟨x, (mem_signShape.mp x.2).1, T.toEquiv.apply_symm_apply y⟩
  · rw [if_neg hr]
    simp only [mem_sliceLabels, Finset.notMem_empty, iff_false]
    rintro ⟨x, hxr, _⟩
    exact hr (hxr.symm.trans (mem_signShape.mp x.2).1)

/-- There is only one row tabloid of one-row shape. -/
noncomputable instance trivialShape_rowTabloid_subsingleton (n : ℕ) :
    Subsingleton (RowTabloid (trivialShape n)) := ⟨fun A B => by
  apply SliceTabloid.ext
  funext r
  obtain ⟨T, hT⟩ := A.realized
  obtain ⟨U, hU⟩ := B.realized
  rw [hT, hU, sliceLabels_trivialShape, sliceLabels_trivialShape]⟩

/-- There is only one column tabloid of one-column shape. -/
noncomputable instance signShape_columnTabloid_subsingleton (n : ℕ) :
    Subsingleton (ColumnTabloid (signShape n)) := ⟨fun A B => by
  apply SliceTabloid.ext
  funext r
  obtain ⟨T, hT⟩ := A.realized
  obtain ⟨U, hU⟩ := B.realized
  rw [hT, hU, sliceLabels_signShape, sliceLabels_signShape]⟩

/-- A singleton row-tabloid permutation space is one-dimensional. -/
theorem finrank_rowTabloidSpace_eq_one_of_subsingleton
    (𝕜 : Type*) [Field 𝕜] (μ : YoungDiagram) [Subsingleton (RowTabloid μ)] :
    Module.finrank 𝕜 (MonoidAlgebra 𝕜 (RowTabloid μ)) = 1 := by
  rw [(MonoidAlgebra.coeffLinearEquiv 𝕜).finrank_eq, Module.finrank_finsupp_self]
  exact Fintype.card_eq_one_iff.mpr
    ⟨rowTabloidOf (YoungTableau.canonical μ), fun _ => Subsingleton.elim _ _⟩

/-- A nonzero Specht submodule of a singleton row-tabloid space is everything. -/
theorem spechtSubmodule_eq_top_of_subsingleton
    (𝕜 : Type*) [Field 𝕜] (μ : YoungDiagram) [Subsingleton (RowTabloid μ)] :
    spechtSubmodule 𝕜 μ = ⊤ := by
  letI : Nontrivial (spechtSubmodule 𝕜 μ) := spechtSubmodule_nontrivial 𝕜 μ
  apply Submodule.eq_top_of_finrank_eq
  have hpos : 0 < Module.finrank 𝕜 (spechtSubmodule 𝕜 μ) := Module.finrank_pos
  have hle := Submodule.finrank_le (spechtSubmodule 𝕜 μ)
  rw [finrank_rowTabloidSpace_eq_one_of_subsingleton 𝕜 μ] at hle ⊢
  omega

/-- A permutation representation on a subsingleton type is trivial. -/
theorem rowTabloidRepresentation_eq_id_of_subsingleton
    (𝕜 : Type*) [Field 𝕜] (μ : YoungDiagram) [Subsingleton (RowTabloid μ)]
    (g : Sym μ.card) : rowTabloidRepresentation 𝕜 μ g = LinearMap.id := by
  apply MonoidAlgebra.lhom_ext'
  intro A
  apply LinearMap.ext
  intro a
  simp [rowTabloidRepresentation, sliceRepresentation, Subsingleton.elim (g • A) A]

/-- The restricted Specht action on a singleton row-tabloid space is trivial. -/
theorem spechtRepresentation_apply_of_subsingleton
    (𝕜 : Type*) [Field 𝕜] (μ : YoungDiagram) [Subsingleton (RowTabloid μ)]
    (g : Sym μ.card) (v : spechtSubmodule 𝕜 μ) : spechtRepresentation 𝕜 μ g v = v := by
  apply Subtype.ext
  change rowTabloidRepresentation 𝕜 μ g v.1 = v.1
  rw [rowTabloidRepresentation_eq_id_of_subsingleton]
  rfl

/-- A singleton row-tabloid Specht representation is equivalent to the trivial
representation. -/
noncomputable def spechtEquivTrivialOfSubsingleton
    (𝕜 : Type*) [Field 𝕜] (μ : YoungDiagram) [Subsingleton (RowTabloid μ)] :
    (spechtRepresentation 𝕜 μ).Equiv (Representation.trivial 𝕜 (Sym μ.card) 𝕜) := by
  letI : One (RowTabloid μ) := ⟨rowTabloidOf (YoungTableau.canonical μ)⟩
  let e := (LinearEquiv.ofTop (spechtSubmodule 𝕜 μ)
    (spechtSubmodule_eq_top_of_subsingleton 𝕜 μ)).trans
      (MonoidAlgebra.uniqueLinearEquiv 𝕜 (RowTabloid μ))
  exact Representation.Equiv.mk e (fun g => by
    apply LinearMap.ext
    intro v
    change e (spechtRepresentation 𝕜 μ g v) = e v
    rw [spechtRepresentation_apply_of_subsingleton])

/-- A singleton row-tabloid Specht representation is irreducible. -/
theorem specht_isIrreducible_of_subsingleton
    (𝕜 : Type*) [Field 𝕜] (μ : YoungDiagram) [Subsingleton (RowTabloid μ)] :
    (spechtRepresentation 𝕜 μ).IsIrreducible := by
  apply isIrreducible_of_finrank_eq_one
  rw [(LinearEquiv.ofTop (spechtSubmodule 𝕜 μ)
    (spechtSubmodule_eq_top_of_subsingleton 𝕜 μ)).finrank_eq]
  exact finrank_rowTabloidSpace_eq_one_of_subsingleton 𝕜 μ

/-- Every filling of one-column shape has full column stabilizer. -/
theorem columnStabilizer_eq_top_signShape {n : ℕ} (T : YoungTableau (signShape n)) :
    columnStabilizer T = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro σ
  rw [mem_columnStabilizer]
  exact Subsingleton.elim _ _

/-- The one-row Specht representation is the actual trivial representation. -/
noncomputable def trivialSpechtEquiv (n : ℕ) :
    (spechtRepresentation ℂ (trivialShape n)).Equiv
      (Representation.trivial ℂ (Sym (trivialShape n).card) ℂ) :=
  spechtEquivTrivialOfSubsingleton ℂ (trivialShape n)

/-- The one-column Specht representation is the actual sign representation,
up to the definitional rank equality. -/
noncomputable def signSpechtEquiv (n : ℕ) :
    (spechtRepresentation ℂ (signShape n)).Equiv
      (scalarSignRepresentation ℂ (signShape n).card) :=
  spechtEquivSign ℂ (YoungTableau.canonical (signShape n))
    (columnStabilizer_eq_top_signShape _)

/-- The field-general sign representation agrees with the accepted complex one. -/
theorem scalarSignRepresentation_complex_eq (n : ℕ) :
    scalarSignRepresentation ℂ n = signRepresentation n := by
  apply DFunLike.ext _ _
  intro g
  apply LinearMap.ext
  intro z
  simp [signRepresentation_apply, signScalar]

/-- The one-row Specht representation is irreducible. -/
theorem trivialSpecht_isIrreducible (n : ℕ) :
    (spechtRepresentation ℂ (trivialShape n)).IsIrreducible :=
  specht_isIrreducible_of_subsingleton ℂ (trivialShape n)

/-- The one-column Specht representation is irreducible. -/
theorem signSpecht_isIrreducible (n : ℕ) :
    (spechtRepresentation ℂ (signShape n)).IsIrreducible := by
  apply isIrreducible_of_finrank_eq_one
  exact finrank_spechtSubmodule_eq_one_of_columnStabilizer_eq_top ℂ
    (YoungTableau.canonical (signShape n)) (columnStabilizer_eq_top_signShape _)

/-- The one-row Specht degree is one. -/
theorem finrank_trivialSpecht (n : ℕ) :
    Module.finrank ℂ (spechtSubmodule ℂ (trivialShape n)) = 1 := by
  rw [(LinearEquiv.ofTop (spechtSubmodule ℂ (trivialShape n))
    (spechtSubmodule_eq_top_of_subsingleton ℂ (trivialShape n))).finrank_eq]
  exact finrank_rowTabloidSpace_eq_one_of_subsingleton ℂ (trivialShape n)

/-- The one-column Specht degree is one. -/
theorem finrank_signSpecht (n : ℕ) :
    Module.finrank ℂ (spechtSubmodule ℂ (signShape n)) = 1 :=
  finrank_spechtSubmodule_eq_one_of_columnStabilizer_eq_top ℂ
    (YoungTableau.canonical (signShape n)) (columnStabilizer_eq_top_signShape _)

end

end LargestTypicalDegrees
