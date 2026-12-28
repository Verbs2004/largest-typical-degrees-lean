import CompleteFDRepCoverage

/-!
# Trivial and sign representations

One-dimensional complex representations are irreducible.  This constructs the
actual trivial and sign representations of every symmetric group and selects
their unique indices in any complete Wedderburn family.
-/

noncomputable section

open scoped BigOperators Classical
open CategoryTheory

namespace LargestTypicalDegrees

/-- Every complex representation on the one-dimensional space `ℂ` is
irreducible. -/
theorem oneDimensional_isIrreducible {G : Type*} [Group G]
    (ρ : Representation ℂ G ℂ) : ρ.IsIrreducible := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule,
    isSimpleModule_iff_toSpanSingleton_surjective]
  constructor
  · change Nontrivial ℂ
    infer_instance
  · intro x hx y
    let x0 : ℂ := ρ.asModuleEquiv x
    let y0 : ℂ := ρ.asModuleEquiv y
    have hx0 : x0 ≠ 0 := by
      intro h
      apply hx
      apply ρ.asModuleEquiv.injective
      simpa [x0] using h
    refine ⟨MonoidAlgebra.single 1 (y0 * x0⁻¹), ?_⟩
    rw [LinearMap.toSpanSingleton_apply, Representation.single_smul]
    simp only [map_one, Module.End.one_apply, smul_eq_mul]
    change (y0 * x0⁻¹) * x0 = y0
    field_simp [hx0]

/-- The `FDRep` on a one-dimensional complex space is simple. -/
theorem simple_oneDimensionalFDRep {G : Type} [Group G] [Fintype G]
    (ρ : Representation ℂ G ℂ) : Simple (FDRep.of ρ) := by
  letI : ρ.IsIrreducible := oneDimensional_isIrreducible ρ
  rw [FDRep.simple_iff_end_is_rank_one]
  let V := FDRep.of ρ
  let E := (Representation.linHom.invariantsEquivFDRepHom V V).symm.trans
    (Representation.invariantsEquivIntertwiningMap V.ρ V.ρ)
  change Module.finrank ℂ (V ⟶ V) = 1
  rw [E.finrank_eq]
  change Module.finrank ℂ (ρ.IntertwiningMap ρ) = 1
  exact Representation.IsIrreducible.finrank_intertwiningMap_self ρ

/-- The trivial complex representation on `ℂ`. -/
noncomputable def trivialComplexFDRep (G : Type*) [Group G] [Fintype G] : FDRep ℂ G :=
  FDRep.of (Representation.trivial ℂ G ℂ)

/-- The sign homomorphism into the units of `ℂ`. -/
noncomputable def complexSign (n : ℕ) : Sym n →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp Equiv.Perm.sign

@[simp] theorem complexSign_coe (n : ℕ) (g : Sym n) :
    (complexSign n g : ℂ) = ((Equiv.Perm.sign g : ℤ) : ℂ) := by
  simp [complexSign, Units.coe_map]

/-- The sign representation of the symmetric group on `ℂ`. -/
noncomputable def signRepresentation (n : ℕ) : Representation ℂ (Sym n) ℂ where
  toFun g := (complexSign n g : ℂ) • 1
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, Units.val_mul, mul_smul]
    apply LinearMap.ext
    intro z
    simp [mul_comm]
    ring

@[simp] theorem signRepresentation_apply (n : ℕ) (g : Sym n) (z : ℂ) :
    signRepresentation n g z = ((Equiv.Perm.sign g : ℤ) : ℂ) * z := by
  simp [signRepresentation]

/-- The sign representation as a finite-dimensional representation. -/
noncomputable def signFDRep (n : ℕ) : FDRep ℂ (Sym n) :=
  FDRep.of (signRepresentation n)

/-- The trivial representation is simple. -/
instance simple_trivialComplexFDRep (G : Type) [Group G] [Fintype G] :
    Simple (trivialComplexFDRep G) :=
  simple_oneDimensionalFDRep (Representation.trivial ℂ G ℂ)

/-- The sign representation is simple. -/
instance simple_signFDRep (n : ℕ) : Simple (signFDRep n) :=
  simple_oneDimensionalFDRep (signRepresentation n)

namespace CompleteFDRepData

variable {G : Type} [Group G] [Fintype G]
variable (D : CompleteFDRepData G) (hG : Ambivalent G)

local instance : Fintype D.Index := D.fintypeIndex
local instance (a : D.Index) : Simple (D.rep a) := D.simple a

include hG

/-- The unique index representing the trivial representation. -/
noncomputable def trivialIndex : D.Index :=
  (D.existsUnique_iso_rep hG (trivialComplexFDRep G)).choose

/-- The trivial index represents the trivial representation. -/
theorem trivialIndex_spec :
    Nonempty (trivialComplexFDRep G ≅ D.rep (D.trivialIndex hG)) :=
  (D.existsUnique_iso_rep hG (trivialComplexFDRep G)).choose_spec.1

/-- The trivial representation has degree one at its selected index. -/
@[simp] theorem finrank_trivialIndex :
    Module.finrank ℂ (D.rep (D.trivialIndex hG)) = 1 := by
  have h := (FDRep.isoToLinearEquiv (D.trivialIndex_spec hG).some).finrank_eq
  change Module.finrank ℂ ℂ = Module.finrank ℂ (D.rep (D.trivialIndex hG)) at h
  exact h.symm.trans (Module.finrank_self ℂ)

/-- The degree recorded by the constructed character table is one at the
trivial index. -/
@[simp] theorem degree_trivialIndex :
    (D.toRealCharacterTable hG).degree (D.trivialIndex hG) = 1 :=
  D.finrank_trivialIndex hG

end CompleteFDRepData

/-- The unique index representing the sign representation in a complete family
of symmetric-group representations. -/
noncomputable def signIndex {n : ℕ} (D : CompleteFDRepData (Sym n))
    (hG : Ambivalent (Sym n)) : D.Index :=
  (D.existsUnique_iso_rep hG (signFDRep n)).choose

/-- The sign index represents the sign representation. -/
theorem signIndex_spec {n : ℕ} (D : CompleteFDRepData (Sym n))
    (hG : Ambivalent (Sym n)) :
    Nonempty (signFDRep n ≅ D.rep (signIndex D hG)) :=
  (D.existsUnique_iso_rep hG (signFDRep n)).choose_spec.1

/-- The sign representation has degree one at its selected index. -/
@[simp] theorem finrank_signIndex {n : ℕ} (D : CompleteFDRepData (Sym n))
    (hG : Ambivalent (Sym n)) :
    Module.finrank ℂ (D.rep (signIndex D hG)) = 1 := by
  have h := (FDRep.isoToLinearEquiv (signIndex_spec D hG).some).finrank_eq
  change Module.finrank ℂ ℂ = Module.finrank ℂ (D.rep (signIndex D hG)) at h
  exact h.symm.trans (Module.finrank_self ℂ)

/-- Character-table degree of the sign representation. -/
@[simp] theorem degree_signIndex {n : ℕ} (D : CompleteFDRepData (Sym n))
    (hG : Ambivalent (Sym n)) :
    (D.toRealCharacterTable hG).degree (signIndex D hG) = 1 :=
  finrank_signIndex D hG

/-- At the trivial index, the representation degree agrees with the standard
-tableau count of the row partition. -/
theorem trivialIndex_degree_eq_tableauCount {n : ℕ}
    (D : CompleteFDRepData (Sym n)) (hG : Ambivalent (Sym n)) :
    (D.toRealCharacterTable hG).degree (D.trivialIndex hG) =
      partitionStandardTableauCount (Nat.Partition.indiscrete n) := by
  rw [D.degree_trivialIndex hG, partitionStandardTableauCount_indiscrete]

/-- At the sign index, the representation degree agrees with the standard
-tableau count of the column partition. -/
theorem signIndex_degree_eq_tableauCount {n : ℕ}
    (D : CompleteFDRepData (Sym n)) (hG : Ambivalent (Sym n)) :
    (D.toRealCharacterTable hG).degree (signIndex D hG) =
      partitionStandardTableauCount (columnPartition n) := by
  rw [degree_signIndex D hG, partitionStandardTableauCount_columnPartition]

end LargestTypicalDegrees
