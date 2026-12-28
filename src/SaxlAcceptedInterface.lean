import SaxlSpechtClassification
import PartitionYoungDiagram

/-!
# Accepted-partition interface for the word-space Specht classification

The external word-space `partitionDiagram` is definitionally the accepted
`partitionToYoungDiagram`.  This file restates general irreducibility, pairwise
shape rigidity, and classification directly on the accepted canonical diagram.
No standard-tableau dimension formula is asserted.
-/

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The external and accepted partition-to-diagram constructions coincide. -/
theorem saxlPartitionDiagram_eq {n : ℕ} (P : Nat.Partition n) :
    OAI.Saxl.partitionDiagram P = partitionToYoungDiagram P := rfl

/-- A canonical word-space tableau on the accepted diagram of a partition. -/
noncomputable def acceptedSaxlTableau {n : ℕ} (P : Nat.Partition n) :
    OAI.Saxl.Tableau n (partitionYoungDiagramEquiv n P).1 :=
  OAI.Saxl.canonicalTableau _ (partitionYoungDiagramEquiv_apply_card P)

/-- The accepted canonical tableau agrees with the external one. -/
theorem acceptedSaxlTableau_eq {n : ℕ} (P : Nat.Partition n) :
    acceptedSaxlTableau P = OAI.Saxl.partitionTableau P := rfl

/-- Every accepted-partition word-space Specht module is irreducible. -/
theorem acceptedSaxlTableau_isIrreducible {n : ℕ} (P : Nat.Partition n) :
    (OAI.Saxl.spechtRep (acceptedSaxlTableau P)).IsIrreducible :=
  OAI.Saxl.specht_irreducible _

/-- Two accepted-partition Specht modules are equivalent precisely when their
partition indices agree. -/
theorem nonempty_acceptedSaxl_equiv_iff {n : ℕ} (P Q : Nat.Partition n) :
    Nonempty ((OAI.Saxl.spechtRep (acceptedSaxlTableau P)).Equiv
      (OAI.Saxl.spechtRep (acceptedSaxlTableau Q))) ↔ P = Q := by
  constructor
  · rintro ⟨e⟩
    apply (partitionYoungDiagramEquiv n).injective
    apply Subtype.ext
    exact OAI.Saxl.specht_shape_rigidity _ _ e
  · rintro rfl
    exact ⟨Representation.Equiv.refl _⟩

/-- Different accepted partitions give nonisomorphic Specht representations. -/
theorem not_nonempty_acceptedSaxl_equiv {n : ℕ} {P Q : Nat.Partition n}
    (hPQ : P ≠ Q) :
    ¬ Nonempty ((OAI.Saxl.spechtRep (acceptedSaxlTableau P)).Equiv
      (OAI.Saxl.spechtRep (acceptedSaxlTableau Q))) := by
  intro h
  exact hPQ ((nonempty_acceptedSaxl_equiv_iff P Q).mp h)

/-- Every complex finite-dimensional irreducible symmetric-group
representation is equivalent to an accepted-partition Specht module. -/
theorem irreducible_equiv_acceptedSaxl {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) [ρ.IsIrreducible] :
    ∃ P : Nat.Partition n,
      Nonempty (ρ.Equiv (OAI.Saxl.spechtRep (acceptedSaxlTableau P))) := by
  exact OAI.Saxl.irreducible_equiv_specht ρ

/-- Every irreducible degree is the dimension of an accepted-partition Specht
module.  Identification of that dimension with a standard-tableau count is a
separate, still unproved step. -/
theorem irreducible_finrank_eq_acceptedSaxl {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) [ρ.IsIrreducible] :
    ∃ P : Nat.Partition n,
      Module.finrank ℂ V = Module.finrank ℂ (OAI.Saxl.Specht (acceptedSaxlTableau P)) := by
  obtain ⟨P, ⟨e⟩⟩ := irreducible_equiv_acceptedSaxl ρ
  exact ⟨P, e.toLinearEquiv.finrank_eq⟩

end

end LargestTypicalDegrees
