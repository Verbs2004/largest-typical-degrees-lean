import CanonicalSaxlKronecker

/-!
# Canonical partition tables and the remaining Specht dimension interface

This file corrects the earlier cardinality-only partition indexing of the
Wedderburn table.  It also constructs a definitionally partition-indexed
complete family whose entries are the accepted word-space Specht modules.
The standard-tableau dimension formula is kept as a separate proposition.
-/

noncomputable section

open CategoryTheory
open scoped BigOperators Classical TensorProduct

namespace LargestTypicalDegrees

/-- The still-separate all-shape dimension theorem for accepted word-space
Specht modules.  This is a proposition, not an axiom or an instance. -/
def AcceptedSaxlDimensionFormula (n : ℕ) : Prop :=
  ∀ P : Nat.Partition n,
    Module.finrank ℂ (OAI.Saxl.Specht (acceptedSaxlTableau P)) =
      partitionStandardTableauCount P

namespace CompleteFDRepData

variable {n : ℕ} (D : CompleteFDRepData (Sym n))

local instance : Fintype D.Index := D.fintypeIndex
local instance (a : D.Index) : CategoryTheory.Simple (D.rep a) := D.simple a

/-- Canonical labels as an equivalence from complete-family indices to
partitions. -/
noncomputable def canonicalPartitionEquiv : D.Index ≃ Nat.Partition n :=
  D.partitionIndexEquiv.symm

@[simp] theorem canonicalPartitionEquiv_apply (a : D.Index) :
    D.canonicalPartitionEquiv a = D.canonicalPartition a := rfl

/-- If the separate Specht dimension formula is available, every degree in the
complete-family character table is its canonical partition's tableau count. -/
theorem degree_eq_partitionStandardTableauCount_of_dimension
    (hdim : AcceptedSaxlDimensionFormula n) (a : D.Index) :
    (D.toRealCharacterTable (ambivalent_sym n)).degree a =
      partitionStandardTableauCount (D.canonicalPartition a) := by
  rw [D.degree_eq_acceptedSaxl_finrank]
  exact hdim (D.canonicalPartition a)

/-- The canonical Specht family's coefficients are definitionally indexed by
partitions and equal the actual word-space Kronecker coefficients. -/
theorem canonicalSaxlReindex_coeff (P Q R : Nat.Partition n) :
    D.canonicalSaxlReindex.coeff P Q R =
      OAI.Saxl.kronecker (acceptedSaxlTableau P) (acceptedSaxlTableau Q)
        (acceptedSaxlTableau R) := by
  apply Nat.cast_injective (R := ℂ)
  calc
    (D.canonicalSaxlReindex.coeff P Q R : ℂ) =
        (Nat.card (Sym n) : ℂ)⁻¹ * ∑ x : Sym n,
          (D.canonicalSaxlReindex.rep P).character x *
          (D.canonicalSaxlReindex.rep Q).character x *
          (D.canonicalSaxlReindex.rep R).character x :=
      D.canonicalSaxlReindex.coeff_cast_character_average P Q R
    _ = (OAI.Saxl.kronecker (acceptedSaxlTableau P) (acceptedSaxlTableau Q)
        (acceptedSaxlTableau R) : ℂ) := by
      rw [acceptedSaxl_kronecker_cast_character_average]
      rfl

/-- Character of the definitionally canonical Specht family. -/
theorem canonicalSaxlReindex_character (P : Nat.Partition n) :
    (D.canonicalSaxlReindex.rep P).character =
      (OAI.Saxl.spechtRep (acceptedSaxlTableau P)).character := rfl

/-- Degree of the definitionally canonical Specht family. -/
theorem canonicalSaxlReindex_degree (P : Nat.Partition n) :
    (D.canonicalSaxlReindex.toRealCharacterTable (ambivalent_sym n)).degree P =
      Module.finrank ℂ (OAI.Saxl.Specht (acceptedSaxlTableau P)) := rfl

/-- Coefficients of the character table constructed directly from the accepted
Specht family. -/
theorem canonicalSaxlReindex_table_coeff (P Q R : Nat.Partition n) :
    (D.canonicalSaxlReindex.toRealCharacterTable (ambivalent_sym n)).coeff P Q R =
      OAI.Saxl.kronecker (acceptedSaxlTableau P) (acceptedSaxlTableau Q)
        (acceptedSaxlTableau R) :=
  D.canonicalSaxlReindex_coeff P Q R

end CompleteFDRepData

/-- A complete finite-dimensional representation family indexed directly by
partitions, with the actual accepted Specht module at every index. -/
noncomputable def canonicalSymmetricSaxlFDRepData (n : ℕ) :
    CompleteFDRepData (Sym n) :=
  (completeFDRepData (Sym n)).canonicalSaxlReindex

@[simp] theorem canonicalSymmetricSaxlFDRepData_rep {n : ℕ} (P : Nat.Partition n) :
    (canonicalSymmetricSaxlFDRepData n).rep P = acceptedSaxlFDRep P := rfl

/-- A genuine real character table with canonical partition indexing and the
actual accepted Specht representations. -/
noncomputable def canonicalSymmetricSaxlPartitionTable (n : ℕ) :
    PartitionRealCharacterTable n where
  table := (canonicalSymmetricSaxlFDRepData n).toRealCharacterTable (ambivalent_sym n)
  indexEquiv := Equiv.refl _

@[simp] theorem canonicalSymmetricSaxlPartitionTable_indexEquiv {n : ℕ} :
    (canonicalSymmetricSaxlPartitionTable n).indexEquiv = Equiv.refl _ := rfl

/-- The canonical table's degree is an accepted Specht finrank. -/
theorem canonicalSymmetricSaxlPartitionTable_degree {n : ℕ} (P : Nat.Partition n) :
    (canonicalSymmetricSaxlPartitionTable n).table.degree P =
      Module.finrank ℂ (OAI.Saxl.Specht (acceptedSaxlTableau P)) := rfl

/-- The canonical table's character is the real part of the actual accepted
Specht character. -/
theorem canonicalSymmetricSaxlPartitionTable_character {n : ℕ} (P : Nat.Partition n) :
    (canonicalSymmetricSaxlPartitionTable n).table.char P =
      fun x => ((OAI.Saxl.spechtRep (acceptedSaxlTableau P)).character x).re := rfl

/-- The canonical table's Kronecker coefficient is the actual accepted
word-space intertwining-space coefficient. -/
theorem canonicalSymmetricSaxlPartitionTable_coeff {n : ℕ} (P Q R : Nat.Partition n) :
    (canonicalSymmetricSaxlPartitionTable n).table.coeff P Q R =
      OAI.Saxl.kronecker (acceptedSaxlTableau P) (acceptedSaxlTableau Q)
        (acceptedSaxlTableau R) :=
  (completeFDRepData (Sym n)).canonicalSaxlReindex_table_coeff P Q R

/-- Correct an old, cardinality-only Wedderburn partition label to the canonical
Specht label of the same block. -/
noncomputable def canonicalizeWedderburnPartitionLabel (n : ℕ) :
    Nat.Partition n ≃ Nat.Partition n :=
  (symmetricPartitionRealCharacterTable n).indexEquiv.symm.trans
    (completeFDRepData (Sym n)).canonicalPartitionEquiv

@[simp] theorem canonicalizeWedderburnPartitionLabel_apply {n : ℕ}
    (P : Nat.Partition n) :
    canonicalizeWedderburnPartitionLabel n P =
      wedderburnCanonicalPartition
        ((symmetricPartitionRealCharacterTable n).indexEquiv.symm P) := rfl

/-- The representation at an old partition label is the accepted Specht module
at the corrected canonical label. -/
theorem symmetricPartitionTable_rep_equiv_acceptedSaxl {n : ℕ} (P : Nat.Partition n) :
    Nonempty ((completeFDRepData (Sym n)).rep
        ((symmetricPartitionRealCharacterTable n).indexEquiv.symm P) ≅
      acceptedSaxlFDRep (canonicalizeWedderburnPartitionLabel n P)) :=
  (completeFDRepData (Sym n)).rep_canonicalPartition_spec _

/-- Character transport for the old arbitrary partition indexing. -/
theorem symmetricPartitionTable_character_eq_acceptedSaxl {n : ℕ} (P : Nat.Partition n) :
    (symmetricPartitionRealCharacterTable n).table.char
        ((symmetricPartitionRealCharacterTable n).indexEquiv.symm P) =
      fun x => ((OAI.Saxl.spechtRep
        (acceptedSaxlTableau (canonicalizeWedderburnPartitionLabel n P))).character x).re :=
  symmetricRealCharacterTable_character_eq_acceptedSaxl _

/-- Degree transport for the old arbitrary partition indexing. -/
theorem symmetricPartitionTable_degree_eq_acceptedSaxl_finrank {n : ℕ}
    (P : Nat.Partition n) :
    (symmetricPartitionRealCharacterTable n).table.degree
        ((symmetricPartitionRealCharacterTable n).indexEquiv.symm P) =
      Module.finrank ℂ (OAI.Saxl.Specht
        (acceptedSaxlTableau (canonicalizeWedderburnPartitionLabel n P))) :=
  symmetricRealCharacterTable_degree_eq_acceptedSaxl_finrank _

/-- Kronecker transport for the old arbitrary partition indexing. -/
theorem symmetricPartitionTable_coeff_eq_acceptedSaxl_kronecker {n : ℕ}
    (P Q R : Nat.Partition n) :
    (symmetricPartitionRealCharacterTable n).table.coeff
        ((symmetricPartitionRealCharacterTable n).indexEquiv.symm P)
        ((symmetricPartitionRealCharacterTable n).indexEquiv.symm Q)
        ((symmetricPartitionRealCharacterTable n).indexEquiv.symm R) =
      OAI.Saxl.kronecker
        (acceptedSaxlTableau (canonicalizeWedderburnPartitionLabel n P))
        (acceptedSaxlTableau (canonicalizeWedderburnPartitionLabel n Q))
        (acceptedSaxlTableau (canonicalizeWedderburnPartitionLabel n R)) :=
  symmetricRealCharacterTable_coeff_eq_acceptedSaxl_kronecker _ _ _

/-- **Exact reduction of the canonical-labeling degree gap.**  The accepted
Specht dimension formula is equivalent to the degree assertion for the actual
arbitrary-index Wedderburn table at its canonical labels. -/
theorem acceptedSaxlDimensionFormula_iff_wedderburn_degree (n : ℕ) :
    AcceptedSaxlDimensionFormula n ↔
      ∀ a : (symmetricRealCharacterTable n).Index,
        (symmetricRealCharacterTable n).degree a =
          partitionStandardTableauCount (wedderburnCanonicalPartition a) := by
  constructor
  · intro hdim a
    exact (completeFDRepData (Sym n)).degree_eq_partitionStandardTableauCount_of_dimension
      hdim a
  · intro hdeg P
    calc
      Module.finrank ℂ (OAI.Saxl.Specht (acceptedSaxlTableau P)) =
          (symmetricRealCharacterTable n).degree
            ((completeFDRepData (Sym n)).partitionIndex P) :=
        by
          have hfin := symmetricRealCharacterTable_degree_eq_acceptedSaxl_finrank
            ((completeFDRepData (Sym n)).partitionIndex P)
          have hlabel := (completeFDRepData (Sym n)).canonicalPartition_partitionIndex P
          change (completeFDRepData (Sym n)).canonicalPartition
            ((completeFDRepData (Sym n)).partitionIndex P) = P at hlabel
          change _ = Module.finrank ℂ (OAI.Saxl.Specht (acceptedSaxlTableau
            ((completeFDRepData (Sym n)).canonicalPartition
              ((completeFDRepData (Sym n)).partitionIndex P)))) at hfin
          rw [hlabel] at hfin
          exact hfin.symm
      _ = partitionStandardTableauCount (wedderburnCanonicalPartition
          ((completeFDRepData (Sym n)).partitionIndex P)) := hdeg _
      _ = partitionStandardTableauCount P := by
        have hlabel := (completeFDRepData (Sym n)).canonicalPartition_partitionIndex P
        change partitionStandardTableauCount ((completeFDRepData (Sym n)).canonicalPartition
          ((completeFDRepData (Sym n)).partitionIndex P)) = _
        rw [hlabel]

/-- Conditional canonical-table degree formula, explicitly labeled by its
single remaining input. -/
theorem canonicalSymmetricSaxlPartitionTable_degree_of_dimension {n : ℕ}
    (hdim : AcceptedSaxlDimensionFormula n) (P : Nat.Partition n) :
    (canonicalSymmetricSaxlPartitionTable n).table.degree P =
      partitionStandardTableauCount P := by
  rw [canonicalSymmetricSaxlPartitionTable_degree]
  exact hdim P

end LargestTypicalDegrees
