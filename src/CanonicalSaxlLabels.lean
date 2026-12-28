import SaxlAcceptedInterface
import CompleteFDRepCoverage
import SymmetricRealCharacterTable
import SymmetricPartitionCharacterTable

/-!
# Canonical Specht labels for arbitrary Wedderburn families

The word-space Specht classification gives a canonical partition indexing of
any complete family of simple complex symmetric-group representations.  In
particular this labels the actual Wedderburn blocks, rather than choosing an
index equivalence from a bare cardinality equality.
-/

noncomputable section

open CategoryTheory
open scoped BigOperators Classical TensorProduct

namespace LargestTypicalDegrees

/-- Convert an isomorphism of bundled finite-dimensional representations to an
equivalence of their underlying representations. -/
noncomputable def FDRep.isoToRepresentationEquiv {G : Type*} [Group G]
    {V W : FDRep ℂ G} (i : V ≅ W) : Representation.Equiv V.ρ W.ρ :=
  Representation.Equiv.mk (FDRep.isoToLinearEquiv i) (fun g => by
    rw [FDRep.Iso.conj_ρ i g]
    ext v
    simp [LinearEquiv.conj_apply])

/-- The accepted word-space Specht module as a finite-dimensional complex
representation. -/
noncomputable def acceptedSaxlFDRep {n : ℕ} (P : Nat.Partition n) : FDRep ℂ (Sym n) :=
  FDRep.of (OAI.Saxl.spechtRep (acceptedSaxlTableau P))

/-- Irreducibility gives categorical simplicity for a finite-dimensional
complex representation. -/
theorem simple_FDRep_of_isIrreducible {G : Type} [Group G] [Fintype G]
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    CategoryTheory.Simple (FDRep.of ρ) := by
  rw [FDRep.simple_iff_end_is_rank_one]
  let W := FDRep.of ρ
  let E := (Representation.linHom.invariantsEquivFDRepHom W W).symm.trans
    (Representation.invariantsEquivIntertwiningMap W.ρ W.ρ)
  change Module.finrank ℂ (W ⟶ W) = 1
  rw [E.finrank_eq]
  change Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) = 1
  exact Representation.IsIrreducible.finrank_intertwiningMap_self ρ

/-- Every accepted word-space Specht representation is simple in `FDRep`. -/
instance simple_acceptedSaxlFDRep {n : ℕ} (P : Nat.Partition n) :
    CategoryTheory.Simple (acceptedSaxlFDRep P) := by
  letI := acceptedSaxlTableau_isIrreducible P
  exact simple_FDRep_of_isIrreducible _

namespace CompleteFDRepData

variable {n : ℕ} (D : CompleteFDRepData (Sym n))

local instance : Fintype D.Index := D.fintypeIndex
local instance (a : D.Index) : CategoryTheory.Simple (D.rep a) := D.simple a

/-- The unique Wedderburn index representing an accepted Specht module. -/
noncomputable def partitionIndex (P : Nat.Partition n) : D.Index :=
  (D.existsUnique_iso_rep (ambivalent_sym n) (acceptedSaxlFDRep P)).choose

/-- The defining representation property of `partitionIndex`. -/
theorem partitionIndex_spec (P : Nat.Partition n) :
    Nonempty (acceptedSaxlFDRep P ≅ D.rep (D.partitionIndex P)) :=
  (D.existsUnique_iso_rep (ambivalent_sym n) (acceptedSaxlFDRep P)).choose_spec.1

/-- Distinct partitions cannot be sent to the same complete-family index. -/
theorem partitionIndex_injective : Function.Injective D.partitionIndex := by
  intro P Q hPQ
  apply (nonempty_acceptedSaxl_equiv_iff P Q).mp
  have hrep : Nonempty (D.rep (D.partitionIndex P) ≅ D.rep (D.partitionIndex Q)) :=
    (D.iso_iff _ _).mpr hPQ
  exact ⟨FDRep.isoToRepresentationEquiv
    (((D.partitionIndex_spec P).some.trans hrep.some).trans
      (D.partitionIndex_spec Q).some.symm)⟩

/-- The complete-family indices and partitions have the same finite cardinal. -/
theorem card_index_eq_partition (n : ℕ) (D : CompleteFDRepData (Sym n)) :
    Fintype.card (Nat.Partition n) = Fintype.card D.Index := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (conjClassPartitionEquiv n)).symm.trans D.card_eq.symm

/-- Canonical equivalence between partitions and complete-family indices. -/
noncomputable def partitionIndexEquiv : Nat.Partition n ≃ D.Index :=
  Equiv.ofBijective D.partitionIndex
    ⟨D.partitionIndex_injective, by
      exact (Fintype.bijective_iff_injective_and_card D.partitionIndex).mpr
        ⟨D.partitionIndex_injective, card_index_eq_partition n D⟩ |>.surjective⟩

/-- The inverse canonical Specht label of an arbitrary complete-family index. -/
noncomputable def canonicalPartition (a : D.Index) : Nat.Partition n :=
  D.partitionIndexEquiv.symm a

@[simp] theorem partitionIndex_canonicalPartition (a : D.Index) :
    D.partitionIndex (D.canonicalPartition a) = a :=
  D.partitionIndexEquiv.apply_symm_apply a

@[simp] theorem canonicalPartition_partitionIndex (P : Nat.Partition n) :
    D.canonicalPartition (D.partitionIndex P) = P :=
  D.partitionIndexEquiv.symm_apply_apply P

/-- Every member of the complete family is the accepted Specht module at its
canonical partition label. -/
theorem rep_canonicalPartition_spec (a : D.Index) :
    Nonempty (D.rep a ≅ acceptedSaxlFDRep (D.canonicalPartition a)) := by
  have h := (D.partitionIndex_spec (D.canonicalPartition a)).some.symm
  rw [D.partitionIndex_canonicalPartition a] at h
  exact ⟨h⟩

/-- The same representation equivalence in unbundled form. -/
theorem rep_equiv_acceptedSaxl (a : D.Index) :
    Nonempty (Representation.Equiv (D.rep a).ρ
      (OAI.Saxl.spechtRep (acceptedSaxlTableau (D.canonicalPartition a)))) :=
  ⟨FDRep.isoToRepresentationEquiv (D.rep_canonicalPartition_spec a).some⟩

/-- Canonical labels are equal exactly when their complete-family indices are. -/
theorem canonicalPartition_eq_iff (a b : D.Index) :
    D.canonicalPartition a = D.canonicalPartition b ↔ a = b :=
  D.partitionIndexEquiv.symm.injective.eq_iff

/-- Any representation equivalence to an accepted Specht module determines the
same canonical label; the label does not depend on the chosen isomorphism. -/
theorem canonicalPartition_eq_of_rep_iso (a : D.Index) (P : Nat.Partition n)
    (h : Nonempty (D.rep a ≅ acceptedSaxlFDRep P)) :
    D.canonicalPartition a = P := by
  apply (nonempty_acceptedSaxl_equiv_iff _ _).mp
  exact ⟨FDRep.isoToRepresentationEquiv
    ((D.rep_canonicalPartition_spec a).some.symm.trans h.some)⟩

/-- Every partition label occurs at the index selected by `partitionIndex`. -/
theorem exists_index_canonicalPartition (P : Nat.Partition n) :
    ∃ a : D.Index, D.canonicalPartition a = P :=
  ⟨D.partitionIndex P, D.canonicalPartition_partitionIndex P⟩

/-- The character of a complete-family member is literally the character of the
accepted Specht module at its canonical label. -/
theorem character_eq_acceptedSaxl (a : D.Index) :
    (D.rep a).character =
      (OAI.Saxl.spechtRep (acceptedSaxlTableau (D.canonicalPartition a))).character := by
  exact Representation.char_iso (D.rep_equiv_acceptedSaxl a).some

/-- Every complete-family degree is an accepted-partition Specht finrank. -/
theorem degree_eq_acceptedSaxl_finrank (a : D.Index) :
    (D.toRealCharacterTable (ambivalent_sym n)).degree a =
      Module.finrank ℂ (OAI.Saxl.Specht
        (acceptedSaxlTableau (D.canonicalPartition a))) := by
  exact (FDRep.isoToLinearEquiv (D.rep_canonicalPartition_spec a).some).finrank_eq

/-- Reindex a complete family by its canonical Specht labels. -/
noncomputable def canonicalSaxlReindex : CompleteFDRepData (Sym n) where
  Index := Nat.Partition n
  rep P := acceptedSaxlFDRep P
  simple P := inferInstance
  iso_iff P Q := by
    constructor
    · intro h
      exact (nonempty_acceptedSaxl_equiv_iff P Q).mp
        ⟨FDRep.isoToRepresentationEquiv h.some⟩
    · rintro rfl
      exact ⟨Iso.refl _⟩
  card_eq := by
    rw [← D.card_eq]
    exact Nat.card_congr D.partitionIndexEquiv

/-- The canonical reindexing is definitionally the actual Specht family. -/
@[simp] theorem canonicalSaxlReindex_rep (P : Nat.Partition n) :
    D.canonicalSaxlReindex.rep P = acceptedSaxlFDRep P := rfl

end CompleteFDRepData

/-- The canonical partition label of the actual arbitrary Wedderburn block. -/
noncomputable def wedderburnCanonicalPartition {n : ℕ}
    (a : (completeFDRepData (Sym n)).Index) : Nat.Partition n :=
  (completeFDRepData (Sym n)).canonicalPartition a

/-- Every actual Wedderburn block is isomorphic to the accepted word-space
Specht module at its canonical partition label. -/
theorem wedderburn_rep_equiv_acceptedSaxl {n : ℕ}
    (a : (completeFDRepData (Sym n)).Index) :
    Nonempty ((completeFDRepData (Sym n)).rep a ≅
      acceptedSaxlFDRep (wedderburnCanonicalPartition a)) :=
  (completeFDRepData (Sym n)).rep_canonicalPartition_spec a

/-- The actual arbitrary-index Wedderburn character table has accepted Specht
fingerprint at each canonical label. -/
theorem symmetricRealCharacterTable_character_eq_acceptedSaxl {n : ℕ}
    (a : (symmetricRealCharacterTable n).Index) :
    (symmetricRealCharacterTable n).char a =
      fun x => ((OAI.Saxl.spechtRep
        (acceptedSaxlTableau (wedderburnCanonicalPartition a))).character x).re := by
  funext x
  change (((completeFDRepData (Sym n)).rep a).character x).re = _
  rw [(completeFDRepData (Sym n)).character_eq_acceptedSaxl a]
  rfl

/-- The actual Wedderburn-table degree is an accepted-partition Specht finrank. -/
theorem symmetricRealCharacterTable_degree_eq_acceptedSaxl_finrank {n : ℕ}
    (a : (symmetricRealCharacterTable n).Index) :
    (symmetricRealCharacterTable n).degree a =
      Module.finrank ℂ (OAI.Saxl.Specht
        (acceptedSaxlTableau (wedderburnCanonicalPartition a))) :=
  (completeFDRepData (Sym n)).degree_eq_acceptedSaxl_finrank a

end LargestTypicalDegrees
