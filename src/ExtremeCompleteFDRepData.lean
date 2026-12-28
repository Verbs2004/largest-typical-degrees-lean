import ExtremePartitionTable

/-!
# A partition-indexed complete family with genuine extreme representations

Reindexing preserves simplicity, pairwise nonisomorphism and the class-count
property.  Applied to the adjusted symmetric indexing, this gives a complete
family whose row and column entries are the actual trivial and sign modules.
-/

noncomputable section

open scoped Classical
open CategoryTheory

namespace LargestTypicalDegrees

namespace CompleteFDRepData

variable {G : Type*} [Group G] [Fintype G]

/-- Reindex a complete family of simple representations. -/
noncomputable def reindex (D : CompleteFDRepData G) {ι : Type*} [Fintype ι]
    (e : ι ≃ D.Index) : CompleteFDRepData G where
  Index := ι
  rep i := D.rep (e i)
  simple i := D.simple (e i)
  iso_iff i j := by
    change Nonempty (D.rep (e i) ≅ D.rep (e j)) ↔ i = j
    rw [D.iso_iff]
    exact e.injective.eq_iff
  card_eq := (Nat.card_congr e).trans D.card_eq

@[simp] theorem reindex_rep (D : CompleteFDRepData G) {ι : Type*} [Fintype ι]
    (e : ι ≃ D.Index) (i : ι) : (D.reindex e).rep i = D.rep (e i) := rfl

end CompleteFDRepData

/-- The complete simple family indexed directly by ordinary partitions, with
actual trivial and sign modules at the extreme indices. -/
noncomputable def extremeSymmetricCompleteFDRepData (n : ℕ) :
    CompleteFDRepData (Sym n) :=
  (completeFDRepData (Sym n)).reindex
    (extremeSymmetricPartitionRealCharacterTable n).indexEquiv.symm

/-- Its character table needs no further reindexing. -/
noncomputable def extremeSymmetricCompletePartitionTable (n : ℕ) :
    PartitionRealCharacterTable n where
  table := (extremeSymmetricCompleteFDRepData n).toRealCharacterTable (ambivalent_sym n)
  indexEquiv := Equiv.refl _

@[simp] theorem extremeSymmetricCompleteFDRepData_rep_indiscrete (n : ℕ) :
    (extremeSymmetricCompleteFDRepData n).rep (Nat.Partition.indiscrete n) =
      (completeFDRepData (Sym n)).rep
        ((completeFDRepData (Sym n)).trivialIndex (ambivalent_sym n)) := by
  change (completeFDRepData (Sym n)).rep
    ((extremeSymmetricPartitionRealCharacterTable n).indexEquiv.symm
      (Nat.Partition.indiscrete n)) = _
  rw [extremeSymmetricPartitionRealCharacterTable_symm_trivial]

@[simp] theorem extremeSymmetricCompleteFDRepData_rep_column (n : ℕ) :
    (extremeSymmetricCompleteFDRepData n).rep (columnPartition n) =
      (completeFDRepData (Sym n)).rep
        (signIndex (completeFDRepData (Sym n)) (ambivalent_sym n)) := by
  change (completeFDRepData (Sym n)).rep
    ((extremeSymmetricPartitionRealCharacterTable n).indexEquiv.symm (columnPartition n)) = _
  rw [extremeSymmetricPartitionRealCharacterTable_symm_sign]

/-- The row entry is the actual trivial representation. -/
theorem extremeSymmetricCompleteFDRepData_trivial_spec (n : ℕ) :
    Nonempty (trivialComplexFDRep (Sym n) ≅
      (extremeSymmetricCompleteFDRepData n).rep (Nat.Partition.indiscrete n)) := by
  rw [extremeSymmetricCompleteFDRepData_rep_indiscrete]
  exact (completeFDRepData (Sym n)).trivialIndex_spec (ambivalent_sym n)

/-- The column entry is the actual sign representation. -/
theorem extremeSymmetricCompleteFDRepData_sign_spec (n : ℕ) :
    Nonempty (signFDRep n ≅ (extremeSymmetricCompleteFDRepData n).rep (columnPartition n)) := by
  rw [extremeSymmetricCompleteFDRepData_rep_column]
  exact signIndex_spec (completeFDRepData (Sym n)) (ambivalent_sym n)

@[simp] theorem extremeSymmetricCompletePartitionTable_trivial_degree (n : ℕ) :
    (extremeSymmetricCompletePartitionTable n).table.degree (Nat.Partition.indiscrete n) =
      partitionStandardTableauCount (Nat.Partition.indiscrete n) := by
  change Module.finrank ℂ ((extremeSymmetricCompleteFDRepData n).rep
    (Nat.Partition.indiscrete n)) = _
  rw [extremeSymmetricCompleteFDRepData_rep_indiscrete]
  exact trivialIndex_degree_eq_tableauCount (completeFDRepData (Sym n)) (ambivalent_sym n)

@[simp] theorem extremeSymmetricCompletePartitionTable_sign_degree (n : ℕ) :
    (extremeSymmetricCompletePartitionTable n).table.degree (columnPartition n) =
      partitionStandardTableauCount (columnPartition n) := by
  change Module.finrank ℂ ((extremeSymmetricCompleteFDRepData n).rep (columnPartition n)) = _
  rw [extremeSymmetricCompleteFDRepData_rep_column]
  exact signIndex_degree_eq_tableauCount (completeFDRepData (Sym n)) (ambivalent_sym n)

end LargestTypicalDegrees
