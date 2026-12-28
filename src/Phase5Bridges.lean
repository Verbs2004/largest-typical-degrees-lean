import FinalIntegration
import ExtremeCompleteFDRepData
import DeterminantalDevelopment

/-!
# Bridges between the accepted Phase 4 APIs

The partition/Young-diagram equivalence is implemented once, in
`PartitionYoungDiagram`.  This module identifies the two names used for its
standard-tableau count and transports the tableau and extreme-representation
results to the integration API.  It does not assert the missing general Specht
construction or any BOO/infinite-volume statement.
-/

namespace LargestTypicalDegrees

/-- The two accepted names for the degree of an ordinary partition agree.
The reverse equality is the sole simp rule, avoiding a two-way simp loop. -/
theorem standardTableauDegree_eq_partitionStandardTableauCount {n : ℕ}
    (P : Nat.Partition n) :
    standardTableauDegree P = partitionStandardTableauCount P := rfl

/-- The reverse form is convenient when rewriting accepted tableau lemmas. -/
@[simp] theorem partitionStandardTableauCount_eq_standardTableauDegree {n : ℕ}
    (P : Nat.Partition n) :
    partitionStandardTableauCount P = standardTableauDegree P := rfl

/-- The free tableau module has the integration degree as its finite rank. -/
@[simp] theorem finrank_partitionTableauSpace_eq_standardTableauDegree
    (𝕜 : Type*) [Field 𝕜] {n : ℕ} (P : Nat.Partition n) :
    Module.finrank 𝕜 (partitionTableauSpace 𝕜 P) = standardTableauDegree P := by
  rw [finrank_partitionTableauSpace, partitionStandardTableauCount_eq_standardTableauDegree]

/-- Natural-number hook-length formula in the integration degree API. -/
theorem standardTableauDegree_mul_hookProduct {n : ℕ}
    (P : Nat.Partition n) {k : ℕ}
    (hk : (partitionYoungDiagramEquiv n P).1.colLen 0 ≤ k) :
    standardTableauDegree P * hookProduct (partitionYoungDiagramEquiv n P).1 =
      n.factorial := by
  rw [standardTableauDegree_eq_partitionStandardTableauCount]
  exact partitionStandardTableauCount_mul_hookProduct P hk

/-- Rational hook-length formula in the integration degree API. -/
theorem standardTableauDegree_eq_hook_quotient {n : ℕ}
    (P : Nat.Partition n) {k : ℕ}
    (hk : (partitionYoungDiagramEquiv n P).1.colLen 0 ≤ k) :
    (standardTableauDegree P : ℚ) = (n.factorial : ℚ) /
      (hookProduct (partitionYoungDiagramEquiv n P).1 : ℚ) := by
  rw [standardTableauDegree_eq_partitionStandardTableauCount]
  exact partitionStandardTableauCount_eq_hook_quotient P hk

/-- Natural-division hook-length formula in the integration degree API. -/
theorem standardTableauDegree_eq_factorial_div_hookProduct {n : ℕ}
    (P : Nat.Partition n) {k : ℕ}
    (hk : (partitionYoungDiagramEquiv n P).1.colLen 0 ≤ k) :
    standardTableauDegree P = n.factorial /
      hookProduct (partitionYoungDiagramEquiv n P).1 := by
  rw [standardTableauDegree_eq_partitionStandardTableauCount]
  exact partitionStandardTableauCount_eq_factorial_div_hookProduct P hk

/-- Conjugation preserves the integration degree. -/
@[simp] theorem standardTableauDegree_conjugate {n : ℕ} (P : Nat.Partition n) :
    standardTableauDegree (partitionConjugate P) = standardTableauDegree P := by
  rw [standardTableauDegree_eq_partitionStandardTableauCount,
    standardTableauDegree_eq_partitionStandardTableauCount,
    partitionStandardTableauCount_conjugate]

@[simp] theorem standardTableauDegree_indiscrete (n : ℕ) :
    standardTableauDegree (Nat.Partition.indiscrete n) = 1 := by
  rw [standardTableauDegree_eq_partitionStandardTableauCount,
    partitionStandardTableauCount_indiscrete]

@[simp] theorem standardTableauDegree_columnPartition (n : ℕ) :
    standardTableauDegree (columnPartition n) = 1 := by
  rw [standardTableauDegree_eq_partitionStandardTableauCount,
    partitionStandardTableauCount_columnPartition]

/-- The adjusted table and the reindexed complete family have the same degree
at every ordinary-partition label. -/
@[simp] theorem extremeSymmetricCompletePartitionTable_degree_eq_adjusted
    (n : ℕ) (P : Nat.Partition n) :
    (extremeSymmetricCompletePartitionTable n).table.degree P =
      (extremeSymmetricPartitionRealCharacterTable n).table.degree
        ((extremeSymmetricPartitionRealCharacterTable n).indexEquiv.symm P) := rfl

/-- The trivial entry uses the same degree API as the final integration. -/
@[simp] theorem extremeSymmetricCompletePartitionTable_trivial_degree_standardTableau
    (n : ℕ) :
    (extremeSymmetricCompletePartitionTable n).table.degree
      (Nat.Partition.indiscrete n) =
        standardTableauDegree (Nat.Partition.indiscrete n) := by
  rw [extremeSymmetricCompletePartitionTable_trivial_degree,
    partitionStandardTableauCount_eq_standardTableauDegree]

/-- The sign entry uses the same degree API as the final integration. -/
@[simp] theorem extremeSymmetricCompletePartitionTable_sign_degree_standardTableau
    (n : ℕ) :
    (extremeSymmetricCompletePartitionTable n).table.degree (columnPartition n) =
      standardTableauDegree (columnPartition n) := by
  rw [extremeSymmetricCompletePartitionTable_sign_degree,
    partitionStandardTableauCount_eq_standardTableauDegree]

/-- The adjusted character table's trivial degree in the final integration API. -/
@[simp] theorem extremeSymmetric_trivial_degree_eq_standardTableauDegree (n : ℕ) :
    (extremeSymmetricPartitionRealCharacterTable n).table.degree
      ((extremeSymmetricPartitionRealCharacterTable n).indexEquiv.symm
        (Nat.Partition.indiscrete n)) =
      standardTableauDegree (Nat.Partition.indiscrete n) := by
  rw [extremeSymmetric_trivial_degree_eq_tableauCount,
    partitionStandardTableauCount_eq_standardTableauDegree]

/-- The adjusted character table's sign degree in the final integration API. -/
@[simp] theorem extremeSymmetric_sign_degree_eq_standardTableauDegree (n : ℕ) :
    (extremeSymmetricPartitionRealCharacterTable n).table.degree
      ((extremeSymmetricPartitionRealCharacterTable n).indexEquiv.symm
        (columnPartition n)) = standardTableauDegree (columnPartition n) := by
  rw [extremeSymmetric_sign_degree_eq_tableauCount,
    partitionStandardTableauCount_eq_standardTableauDegree]

end LargestTypicalDegrees
