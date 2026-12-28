import TableauModules
import SymmetricClasses

/-!
# Symmetric-group actions on tableaux and row tabloids

A `YoungTableau` here is an arbitrary bijective filling, not necessarily
standard.  The symmetric group permutes its labels.  A slice tabloid records
the set of labels in every fibre of a projection on cells; taking `Prod.fst`
gives ordinary row tabloids and taking `Prod.snd` gives column tabloids.
This realized-subtype model avoids choosing representatives of row equivalence
classes and makes all actions explicit.
-/

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

/-- An arbitrary bijective filling of a Young diagram. -/
structure YoungTableau (μ : YoungDiagram) where
  entry : μ.cells → Fin μ.card
  bijective : Function.Bijective entry

namespace YoungTableau

variable {μ : YoungDiagram}

/-- The bijection underlying a filling. -/
noncomputable def toEquiv (T : YoungTableau μ) : μ.cells ≃ Fin μ.card :=
  Equiv.ofBijective T.entry T.bijective

@[ext] theorem ext {T U : YoungTableau μ} (h : T.entry = U.entry) : T = U := by
  cases T
  cases U
  congr

/-- A standard tableau forgets its monotonicity condition. -/
def ofStandard (T : StandardYoungTableau μ) : YoungTableau μ where
  entry := T.entry
  bijective := T.bijective

/-- A noncomputably chosen filling, using the canonical finite enumeration of cells. -/
noncomputable def canonical (μ : YoungDiagram) : YoungTableau μ where
  entry := Fintype.equivFinOfCardEq (Fintype.card_coe μ.cells)
  bijective := (Fintype.equivFinOfCardEq (Fintype.card_coe μ.cells)).bijective

noncomputable instance : Fintype (YoungTableau μ) := by
  let f : YoungTableau μ → (μ.cells → Fin μ.card) := fun T => T.entry
  have hf : Function.Injective f := fun _ _ h => ext h
  letI : Finite (YoungTableau μ) := Finite.of_injective f hf
  exact Fintype.ofFinite _

/-- Permute all labels in a filling. -/
instance : SMul (Sym μ.card) (YoungTableau μ) where
  smul σ T :=
    { entry := fun x => σ (T.entry x)
      bijective := σ.bijective.comp T.bijective }

@[simp] theorem smul_entry (σ : Sym μ.card) (T : YoungTableau μ) (x : μ.cells) :
    (σ • T).entry x = σ (T.entry x) := rfl

instance : MulAction (Sym μ.card) (YoungTableau μ) where
  one_smul T := by
    apply ext
    funext x
    rfl
  mul_smul σ τ T := by
    apply ext
    funext x
    rfl

/-- The action on fillings is transitive. -/
theorem exists_smul_eq (T U : YoungTableau μ) :
    ∃ σ : Sym μ.card, σ • T = U := by
  let σ : Sym μ.card := T.toEquiv.symm.trans U.toEquiv
  refine ⟨σ, ?_⟩
  apply ext
  funext x
  change U.toEquiv (T.toEquiv.symm (T.entry x)) = U.entry x
  rw [show T.toEquiv.symm (T.entry x) = x from T.toEquiv.symm_apply_apply x]
  rfl

end YoungTableau

/-- The label sets in the fibres of `proj` on the cells of a tableau. -/
def sliceLabels (μ : YoungDiagram) (proj : ℕ × ℕ → ℕ)
    (T : YoungTableau μ) (r : ℕ) : Finset (Fin μ.card) :=
  ((Finset.univ : Finset μ.cells).filter fun x => proj x.1 = r).image T.entry

/-- A tabloid, represented by its label sets and a realizing filling. -/
structure SliceTabloid (μ : YoungDiagram) (proj : ℕ × ℕ → ℕ) where
  labels : ℕ → Finset (Fin μ.card)
  realized : ∃ T : YoungTableau μ, labels = sliceLabels μ proj T

namespace SliceTabloid

variable {μ : YoungDiagram} {proj : ℕ × ℕ → ℕ}

@[ext] theorem ext {A B : SliceTabloid μ proj} (h : A.labels = B.labels) : A = B := by
  cases A
  cases B
  congr

/-- The tabloid represented by a filling. -/
def ofTableau (T : YoungTableau μ) : SliceTabloid μ proj where
  labels := sliceLabels μ proj T
  realized := ⟨T, rfl⟩

/-- Global label permutation on tabloids. -/
instance : SMul (Sym μ.card) (SliceTabloid μ proj) where
  smul σ A :=
    { labels := fun r => (A.labels r).image σ
      realized := by
        obtain ⟨T, hT⟩ := A.realized
        refine ⟨σ • T, ?_⟩
        rw [hT]
        funext r
        ext y
        simp [sliceLabels] }

@[simp] theorem smul_labels (σ : Sym μ.card) (A : SliceTabloid μ proj) (r : ℕ) :
    (σ • A).labels r = (A.labels r).image σ := rfl

instance : MulAction (Sym μ.card) (SliceTabloid μ proj) where
  one_smul A := by
    apply ext
    funext r
    ext y
    simp
  mul_smul σ τ A := by
    apply ext
    funext r
    ext y
    simp [Function.comp_def]

@[simp] theorem ofTableau_smul (σ : Sym μ.card) (T : YoungTableau μ) :
    ofTableau (proj := proj) (σ • T) = σ • ofTableau (proj := proj) T := by
  apply ext
  funext r
  ext y
  simp [ofTableau, sliceLabels]

/-- Every tabloid is represented by a filling, by definition. -/
theorem ofTableau_surjective :
    Function.Surjective (ofTableau (μ := μ) (proj := proj)) := by
  intro A
  obtain ⟨T, hT⟩ := A.realized
  refine ⟨T, ?_⟩
  apply ext
  exact hT.symm

noncomputable instance : Finite (SliceTabloid μ proj) :=
  Finite.of_surjective (ofTableau (μ := μ) (proj := proj)) ofTableau_surjective

noncomputable instance : Fintype (SliceTabloid μ proj) := Fintype.ofFinite _

end SliceTabloid

/-- Ordinary row tabloids. -/
abbrev RowTabloid (μ : YoungDiagram) := SliceTabloid μ Prod.fst

/-- Column tabloids, used to define the column stabilizer. -/
abbrev ColumnTabloid (μ : YoungDiagram) := SliceTabloid μ Prod.snd

/-- The row tabloid of a filling. -/
def rowTabloidOf {μ : YoungDiagram} (T : YoungTableau μ) : RowTabloid μ :=
  SliceTabloid.ofTableau (proj := Prod.fst) T

/-- The column tabloid of a filling. -/
def columnTabloidOf {μ : YoungDiagram} (T : YoungTableau μ) : ColumnTabloid μ :=
  SliceTabloid.ofTableau (proj := Prod.snd) T

@[simp] theorem rowTabloidOf_smul {μ : YoungDiagram} (σ : Sym μ.card)
    (T : YoungTableau μ) : rowTabloidOf (σ • T) = σ • rowTabloidOf T :=
  SliceTabloid.ofTableau_smul σ T

@[simp] theorem columnTabloidOf_smul {μ : YoungDiagram} (σ : Sym μ.card)
    (T : YoungTableau μ) : columnTabloidOf (σ • T) = σ • columnTabloidOf T :=
  SliceTabloid.ofTableau_smul σ T

/-- The permutation representation on arbitrary bijective fillings. -/
noncomputable def tableauRepresentation (𝕜 : Type*) [Semiring 𝕜] (μ : YoungDiagram) :
    Representation 𝕜 (Sym μ.card) (MonoidAlgebra 𝕜 (YoungTableau μ)) :=
  Representation.ofMulAction 𝕜 (Sym μ.card) (YoungTableau μ)

/-- The permutation representation on slice tabloids. -/
noncomputable def sliceRepresentation (𝕜 : Type*) [Semiring 𝕜]
    (μ : YoungDiagram) (proj : ℕ × ℕ → ℕ) :
    Representation 𝕜 (Sym μ.card) (MonoidAlgebra 𝕜 (SliceTabloid μ proj)) :=
  Representation.ofMulAction 𝕜 (Sym μ.card) (SliceTabloid μ proj)

/-- The row-tabloid permutation representation. -/
noncomputable def rowTabloidRepresentation (𝕜 : Type*) [Semiring 𝕜] (μ : YoungDiagram) :
    Representation 𝕜 (Sym μ.card) (MonoidAlgebra 𝕜 (RowTabloid μ)) :=
  sliceRepresentation 𝕜 μ Prod.fst

/-- Passing from a filling to its slice tabloid, extended linearly. -/
def sliceMap (𝕜 : Type*) [Semiring 𝕜] (μ : YoungDiagram) (proj : ℕ × ℕ → ℕ) :
    MonoidAlgebra 𝕜 (YoungTableau μ) →ₗ[𝕜]
      MonoidAlgebra 𝕜 (SliceTabloid μ proj) :=
  MonoidAlgebra.mapDomainLinearMap 𝕜 𝕜
    (SliceTabloid.ofTableau (μ := μ) (proj := proj))

@[simp] theorem sliceMap_single (𝕜 : Type*) [Semiring 𝕜]
    (μ : YoungDiagram) (proj : ℕ × ℕ → ℕ) (T : YoungTableau μ) (a : 𝕜) :
    sliceMap 𝕜 μ proj (MonoidAlgebra.single T a) =
      MonoidAlgebra.single (SliceTabloid.ofTableau (proj := proj) T) a := by
  simp [sliceMap]

/-- The quotient map from fillings to slice tabloids is equivariant. -/
theorem sliceMap_equivariant (𝕜 : Type*) [Semiring 𝕜]
    (μ : YoungDiagram) (proj : ℕ × ℕ → ℕ) (σ : Sym μ.card)
    (v : MonoidAlgebra 𝕜 (YoungTableau μ)) :
    sliceMap 𝕜 μ proj (tableauRepresentation 𝕜 μ σ v) =
      sliceRepresentation 𝕜 μ proj σ (sliceMap 𝕜 μ proj v) := by
  let F := (sliceMap 𝕜 μ proj).comp (tableauRepresentation 𝕜 μ σ)
  let G := (sliceRepresentation 𝕜 μ proj σ).comp (sliceMap 𝕜 μ proj)
  have hFG : F = G := by
    ext T a
    simp [F, G, tableauRepresentation, sliceRepresentation,
      SliceTabloid.ofTableau_smul]
  exact LinearMap.congr_fun hFG v

/-- The row-stabilizer of a filling. -/
def rowStabilizer {μ : YoungDiagram} (T : YoungTableau μ) : Subgroup (Sym μ.card) :=
  MulAction.stabilizer (Sym μ.card) (rowTabloidOf T)

/-- The column-stabilizer of a filling. -/
def columnStabilizer {μ : YoungDiagram} (T : YoungTableau μ) :
    Subgroup (Sym μ.card) :=
  MulAction.stabilizer (Sym μ.card) (columnTabloidOf T)

@[simp] theorem mem_rowStabilizer {μ : YoungDiagram} {T : YoungTableau μ}
    {σ : Sym μ.card} : σ ∈ rowStabilizer T ↔ σ • rowTabloidOf T = rowTabloidOf T :=
  MulAction.mem_stabilizer_iff

@[simp] theorem mem_columnStabilizer {μ : YoungDiagram} {T : YoungTableau μ}
    {σ : Sym μ.card} : σ ∈ columnStabilizer T ↔ σ • columnTabloidOf T = columnTabloidOf T :=
  MulAction.mem_stabilizer_iff

end

end LargestTypicalDegrees
