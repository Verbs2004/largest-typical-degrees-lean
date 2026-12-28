import PartitionUpper
import SymmetricKroneckerAssembly

/-!
# Hardy--Ramanujan input for the Phase-3 Kronecker assembly

This is the exact `hP` hypothesis used by
`PartitionRealCharacterTable.maximal_kronecker_asymptotic_of_inputs`.
-/

open scoped BigOperators Nat Topology
open Finset Filter Asymptotics

namespace LargestTypicalDegrees

/-- The logarithmic Hardy--Ramanujan asymptotic for the ordinary partition
number, in the exact Phase-3 `partitionCount` API. -/
theorem hardy_ramanujan_log_partitionCount :
    (fun n : ℕ => Real.log (partitionCount n : ℝ) -
      (Real.pi * Real.sqrt (2 / 3)) * Real.sqrt (n : ℝ)) =o[atTop]
        (fun n : ℕ => Real.sqrt (n : ℝ)) := by
  simpa only [partitionCount, HardyRamanujan.pcount] using
    HardyRamanujan.hardyRamanujan_log_pcount

namespace PartitionRealCharacterTable

variable (D : ∀ n, PartitionRealCharacterTable n)

local instance instFintypeIndexHR (n : ℕ) : Fintype (D n).table.Index :=
  (D n).table.fintypeIndex

/-- Phase 3's maximal-Kronecker reduction with Hardy--Ramanujan discharged.
Only the separate global maximal-degree estimate remains as a hypothesis. -/
theorem maximal_kronecker_asymptotic_of_maxDegree {d : ℝ}
    (hM : (fun n : ℕ => Real.log ((D n).table.maxDegree : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ)) =O[atTop]
        paperMaxDegreeError) :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log ((D n).table.maxCoeff : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) - d * Real.sqrt (n : ℝ) +
          C * paperMaxDegreeError n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) -
          (2 * d + Real.pi / Real.sqrt 6) * Real.sqrt (n : ℝ) - ε * Real.sqrt (n : ℝ) ≤
        Real.log ((D n).table.maxCoeff : ℝ)) := by
  exact maximal_kronecker_asymptotic_of_inputs D hM hardy_ramanujan_log_partitionCount

end PartitionRealCharacterTable

/-- The actual symmetric-table maximal-Kronecker reduction, with the
Hardy--Ramanujan input discharged. -/
theorem maximal_kronecker_asymptotic_symmetric_of_maxDegree {d : ℝ}
    (hM : (fun n : ℕ => Real.log ((symmetricRealCharacterTable n).maxDegree : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ)) =O[atTop]
        paperMaxDegreeError) :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log ((symmetricRealCharacterTable n).maxCoeff : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) - d * Real.sqrt (n : ℝ) +
          C * paperMaxDegreeError n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) -
          (2 * d + Real.pi / Real.sqrt 6) * Real.sqrt (n : ℝ) - ε * Real.sqrt (n : ℝ) ≤
        Real.log ((symmetricRealCharacterTable n).maxCoeff : ℝ)) := by
  exact PartitionRealCharacterTable.maximal_kronecker_asymptotic_of_maxDegree
    symmetricPartitionRealCharacterTable hM

end LargestTypicalDegrees

#print axioms LargestTypicalDegrees.hardy_ramanujan_log_partitionCount
#print axioms LargestTypicalDegrees.PartitionRealCharacterTable.maximal_kronecker_asymptotic_of_maxDegree
#print axioms LargestTypicalDegrees.maximal_kronecker_asymptotic_symmetric_of_maxDegree
