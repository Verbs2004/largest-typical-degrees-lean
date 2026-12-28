import MaximalKronecker
import SymmetricKronecker

/-!
# Partition-indexed character tables and maximal Kronecker bounds

A `PartitionRealCharacterTable` is a real character table of `Sym n` together
with an actual equivalence between its irreducible-character indices and
`Nat.Partition n`.  This makes the partition-count input in the maximal
Kronecker asymptotic explicit and avoids a floating finite cardinal.
-/

namespace LargestTypicalDegrees

open scoped BigOperators Nat
open Finset

/-- The ordinary partition number, using Mathlib's finite type of partitions. -/
noncomputable def partitionCount (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- A real symmetric-group character table with the actual partition indexing. -/
structure PartitionRealCharacterTable (n : ℕ) where
  table : RealCharacterTable (Sym n)
  indexEquiv : table.Index ≃ Nat.Partition n

namespace PartitionRealCharacterTable

variable {n : ℕ} (D : PartitionRealCharacterTable n)

local instance instFintypeIndexPartitionKronecker : Fintype D.table.Index :=
  D.table.fintypeIndex

instance nonemptyIndex : Nonempty D.table.Index :=
  ⟨D.indexEquiv.symm (Nat.Partition.indiscrete n)⟩

@[simp] theorem card_index_eq_partitionCount :
    Fintype.card D.table.Index = partitionCount n := by
  exact Fintype.card_congr D.indexEquiv

@[simp] theorem natCard_sym : Nat.card (Sym n) = n.factorial := by
  change Nat.card (Equiv.Perm (Fin n)) = n.factorial
  rw [Nat.card_perm, Nat.card_fin]

/-- Paper-facing upper comparison: the centered logarithmic error of `K` is
at most that of `M`. -/
theorem maximal_upper_error_comparison (d : ℝ) :
    Real.log (D.table.maxCoeff : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ) ≤
      Real.log (D.table.maxDegree : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ) := by
  simpa only [natCard_sym] using
    D.table.maximal_upper_error_comparison (n : ℝ) d

/-- Paper-facing lower comparison with the actual partition number.  If
`eM = log M - log(n!)/2 + d√n` and
`eP = log p(n) - π√(2/3)√n`, then the error of `log K` about
`log(n!)/2 - (2d+π/√6)√n` is at least `2eM-eP/2`. -/
theorem maximal_lower_error_comparison (d : ℝ) :
    2 * (Real.log (D.table.maxDegree : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ)) -
      (1 / 2 : ℝ) * (Real.log (partitionCount n : ℝ) -
        (Real.pi * Real.sqrt (2 / 3)) * Real.sqrt (n : ℝ)) ≤
    Real.log (D.table.maxCoeff : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
      (2 * d + Real.pi / Real.sqrt 6) * Real.sqrt (n : ℝ) := by
  have h := D.table.maximal_lower_error_comparison (n : ℝ) d
    (Real.pi * Real.sqrt (2 / 3))
  rw [D.card_index_eq_partitionCount, natCard_sym] at h
  rw [← pi_mul_sqrt_two_div_three_div_two]
  exact h

/-- Squared form of the two-sided comparison `M²/√(p(n)n!) ≤ K ≤ M`,
with the lower bound kept in the stable fourth-power form. -/
theorem maximal_squared_comparison :
    (D.table.maxDegree : ℝ) ^ 4 ≤
        ((partitionCount n : ℝ) * (n.factorial : ℝ)) * (D.table.maxCoeff : ℝ) ^ 2 ∧
      D.table.maxCoeff ≤ D.table.maxDegree := by
  constructor
  · simpa only [D.card_index_eq_partitionCount, natCard_sym] using
      D.table.maxDegree_fourth_le_card_mul_card_mul_maxCoeff_sq
  · exact D.table.maxCoeff_le_maxDegree

end PartitionRealCharacterTable

end LargestTypicalDegrees
