import MatrixCenter
import CompleteFDRepTable

/-!
# Complete simple representations from Wedderburn blocks

For a finite complex group algebra, each Wedderburn matrix block gives a simple
representation on column vectors.  Different blocks are nonisomorphic, and the
number of blocks is the class number.
-/

noncomputable section

open scoped BigOperators Classical
open CategoryTheory

namespace LargestTypicalDegrees

/-- A matrix with one possibly nonzero column, mapping a vector with nonzero
`j`-coordinate to a prescribed target. -/
def matrixMapTo {n : Type*} [Fintype n] [DecidableEq n]
    (v w : n → ℂ) (j : n) : Matrix n n ℂ :=
  Matrix.of fun a b => if b = j then w a * (v j)⁻¹ else 0

@[simp] theorem matrixMapTo_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {v : n → ℂ} {j : n} (hvj : v j ≠ 0) (w : n → ℂ) :
    (matrixMapTo v w j).mulVec v = w := by
  funext a
  simp [matrixMapTo, Matrix.mulVec, dotProduct, hvj]

/-- The action of a Wedderburn block on its standard column-vector module. -/
noncomputable def blockAlgebraHom {G : Type} [Group G] [Fintype G]
    {n : ℕ} {d : Fin n → ℕ}
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ]
      Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (i : Fin n) :
    MonoidAlgebra ℂ G →ₐ[ℂ] Module.End ℂ (Fin (d i) → ℂ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.comp
    ((Pi.evalAlgHom ℂ (fun i => Matrix (Fin (d i)) (Fin (d i)) ℂ) i).comp e.toAlgHom)

@[simp] theorem blockAlgebraHom_apply {G : Type} [Group G] [Fintype G]
    {n : ℕ} {d : Fin n → ℕ}
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ]
      Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (i : Fin n)
    (a : MonoidAlgebra ℂ G) (v : Fin (d i) → ℂ) :
    blockAlgebraHom e i a v = (e a i).mulVec v := rfl

/-- The representation attached to a Wedderburn block. -/
noncomputable def blockRepresentation {G : Type} [Group G] [Fintype G]
    {n : ℕ} {d : Fin n → ℕ}
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ]
      Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (i : Fin n) :
    Representation ℂ G (Fin (d i) → ℂ) :=
  (MonoidAlgebra.lift ℂ (Module.End ℂ (Fin (d i) → ℂ)) G).symm
    (blockAlgebraHom e i)

@[simp] theorem asAlgebraHom_blockRepresentation {G : Type} [Group G] [Fintype G]
    {n : ℕ} {d : Fin n → ℕ}
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ]
      Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (i : Fin n) :
    (blockRepresentation e i).asAlgebraHom = blockAlgebraHom e i := by
  rw [Representation.asAlgebraHom_def, blockRepresentation,
    Equiv.apply_symm_apply]

@[simp] theorem blockRepresentation_apply {G : Type} [Group G] [Fintype G]
    {n : ℕ} {d : Fin n → ℕ}
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ]
      Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (i : Fin n)
    (g : G) (v : Fin (d i) → ℂ) :
    blockRepresentation e i g v =
      (e (MonoidAlgebra.single g 1) i).mulVec v := by
  rw [blockRepresentation, MonoidAlgebra.lift_symm_apply]
  rfl

/-- Every nonzero vector generates the standard module of a matrix block. -/
theorem blockRepresentation_isIrreducible {G : Type} [Group G] [Fintype G]
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ]
      Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (i : Fin n) :
    (blockRepresentation e i).IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule,
    isSimpleModule_iff_toSpanSingleton_surjective]
  letI : Nontrivial (blockRepresentation e i).asModule := by
    change Nontrivial (Fin (d i) → ℂ)
    infer_instance
  refine ⟨inferInstance, ?_⟩
  intro v hv w
  obtain ⟨j, hvj⟩ := Function.ne_iff.mp hv
  let M : Matrix (Fin (d i)) (Fin (d i)) ℂ := matrixMapTo v w j
  let a : MonoidAlgebra ℂ G := e.symm (Pi.single i M)
  refine ⟨a, ?_⟩
  rw [LinearMap.toSpanSingleton_apply]
  apply (blockRepresentation e i).asModuleEquiv.injective
  rw [Representation.asModuleEquiv_map_smul, asAlgebraHom_blockRepresentation]
  change (e a i).mulVec v = w
  rw [show e a i = M by simp [a]]
  exact matrixMapTo_mulVec hvj w

/-- The finite-dimensional representation attached to a matrix block is
simple in `FDRep`. -/
theorem simple_blockFDRep {G : Type} [Group G] [Fintype G]
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ]
      Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (i : Fin n) :
    CategoryTheory.Simple (FDRep.of (blockRepresentation e i)) := by
  letI : (blockRepresentation e i).IsIrreducible := blockRepresentation_isIrreducible e i
  rw [FDRep.simple_iff_end_is_rank_one]
  let V := FDRep.of (blockRepresentation e i)
  let E := (Representation.linHom.invariantsEquivFDRepHom V V).symm.trans
    (Representation.invariantsEquivIntertwiningMap V.ρ V.ρ)
  change Module.finrank ℂ (V ⟶ V) = 1
  rw [E.finrank_eq]
  change Module.finrank ℂ
    ((blockRepresentation e i).IntertwiningMap (blockRepresentation e i)) = 1
  exact Representation.IsIrreducible.finrank_intertwiningMap_self (blockRepresentation e i)

/-- Conjugation of actions by an isomorphism extends from group elements to the
whole group algebra. -/
theorem fdRep_iso_conj_asAlgebraHom {G : Type} [Group G]
    {V W : FDRep ℂ G} (i : V ≅ W) (a : MonoidAlgebra ℂ G) :
    Representation.asAlgebraHom W.ρ a =
      (FDRep.isoToLinearEquiv i).conj (Representation.asAlgebraHom V.ρ a) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => simpa using FDRep.Iso.conj_ρ i g
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul c a ha => simp only [map_smul, ha]

@[simp] theorem blockAlgebraHom_supported_same {G : Type} [Group G] [Fintype G]
    {n : ℕ} {d : Fin n → ℕ}
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ]
      Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (i : Fin n) :
    blockAlgebraHom e i (e.symm (Pi.single i 1)) = 1 := by
  ext v
  simp [blockAlgebraHom]

@[simp] theorem blockAlgebraHom_supported_ne {G : Type} [Group G] [Fintype G]
    {n : ℕ} {d : Fin n → ℕ}
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ]
      Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) {i j : Fin n} (hij : i ≠ j) :
    blockAlgebraHom e j (e.symm (Pi.single i 1)) = 0 := by
  ext v
  simp [blockAlgebraHom, Pi.single_apply, hij]

/-- Representations of distinct Wedderburn blocks are nonisomorphic. -/
theorem blockFDRep_iso_iff {G : Type} [Group G] [Fintype G]
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ]
      Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) (i j : Fin n) :
    Nonempty (FDRep.of (blockRepresentation e i) ≅
      FDRep.of (blockRepresentation e j)) ↔ i = j := by
  constructor
  · rintro ⟨F⟩
    by_contra hij
    have h := fdRep_iso_conj_asAlgebraHom F (e.symm (Pi.single i 1))
    rw [FDRep.of_ρ', FDRep.of_ρ', asAlgebraHom_blockRepresentation,
      asAlgebraHom_blockRepresentation, blockAlgebraHom_supported_same,
      blockAlgebraHom_supported_ne e hij] at h
    have hconj : (FDRep.isoToLinearEquiv F).conj (1 : Module.End ℂ (Fin (d i) → ℂ)) = 1 := by
      ext v
      simp [LinearEquiv.conj_apply]
    rw [hconj] at h
    exact zero_ne_one h
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- A complete simple family indexed by the Wedderburn blocks. -/
noncomputable def wedderburnCompleteFDRepData (G : Type) [Group G] [Fintype G]
    [Fintype (ConjClasses G)] : CompleteFDRepData G := by
  let h := exists_wedderburn_card_eq_class G
  let n := h.choose
  let d := h.choose_spec.choose
  let hd := h.choose_spec.choose_spec.choose
  let e := h.choose_spec.choose_spec.choose_spec.choose
  let hn := h.choose_spec.choose_spec.choose_spec.choose_spec
  letI (i : Fin n) : NeZero (d i) := hd i
  exact {
    Index := Fin n
    rep := fun i => FDRep.of (blockRepresentation e i)
    simple := fun i => simple_blockFDRep e i
    iso_iff := blockFDRep_iso_iff e
    card_eq := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
      exact hn }

/-- Every finite group has a complete simple family in the sense required by
`CompleteFDRepData`. -/
noncomputable def completeFDRepData (G : Type) [Group G] [Fintype G]
    [Fintype (ConjClasses G)] : CompleteFDRepData G :=
  wedderburnCompleteFDRepData G

end LargestTypicalDegrees
