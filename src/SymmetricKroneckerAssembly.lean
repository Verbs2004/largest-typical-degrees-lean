import SymmetricPartitionCharacterTable
import KroneckerAsymptotics

/-!
# Kronecker asymptotics for the actual symmetric character tables

The generic Section 6 reductions are specialized to the Wedderburn real
character table and its proved partition indexing.  The remaining hypotheses
are exactly the maximal-degree estimate, Hardy--Ramanujan, and the three
Plancherel entropy errors.
-/

noncomputable section

namespace LargestTypicalDegrees

open scoped BigOperators Nat Classical Topology
open Finset Filter MeasureTheory Asymptotics

/-- Maximal-Kronecker asymptotics for the actual symmetric character table,
with only the maximal-degree and partition-count inputs left explicit. -/
theorem maximal_kronecker_asymptotic_symmetric_of_inputs {d : ℝ}
    (hM : (fun n : ℕ => Real.log ((symmetricRealCharacterTable n).maxDegree : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ)) =O[atTop]
        paperMaxDegreeError)
    (hP : (fun n : ℕ => Real.log (partitionCount n : ℝ) -
      (Real.pi * Real.sqrt (2 / 3)) * Real.sqrt (n : ℝ)) =o[atTop]
        (fun n : ℕ => Real.sqrt (n : ℝ))) :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log ((symmetricRealCharacterTable n).maxCoeff : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) - d * Real.sqrt (n : ℝ) +
          C * paperMaxDegreeError n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) -
          (2 * d + Real.pi / Real.sqrt 6) * Real.sqrt (n : ℝ) - ε * Real.sqrt (n : ℝ) ≤
        Real.log ((symmetricRealCharacterTable n).maxCoeff : ℝ)) := by
  exact PartitionRealCharacterTable.maximal_kronecker_asymptotic_of_inputs
    symmetricPartitionRealCharacterTable hM hP

section Typical

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (X : ∀ n, Ω → (symmetricRealCharacterTable n).Triple)
variable [∀ n, MeasurableSpace (symmetricRealCharacterTable n).Triple]
variable [∀ n, MeasurableSingletonClass (symmetricRealCharacterTable n).Triple]

local instance instFintypeSymmetricKroneckerAssembly (n : ℕ) :
    Fintype (symmetricRealCharacterTable n).Index :=
  (symmetricRealCharacterTable n).fintypeIndex

/-- Typical-Kronecker asymptotics for the actual symmetric character table,
with only the three Plancherel entropy errors left explicit. -/
theorem typical_kronecker_asymptotic_symmetric_of_inputs
    (hX : ∀ n, MeasurePreserving (X n) μ
      (RealCharacterTable.plancherelPMF (symmetricRealCharacterTable n)).toMeasure)
    {H : ℝ}
    (hI₁ : ∀ᵐ ω ∂μ, (fun n =>
      (symmetricRealCharacterTable n).information (X n ω).1 -
        H * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError)
    (hI₂ : ∀ᵐ ω ∂μ, (fun n =>
      (symmetricRealCharacterTable n).information (X n ω).2.1 -
        H * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError)
    (hI₃ : ∀ᵐ ω ∂μ, (fun n =>
      (symmetricRealCharacterTable n).information (X n ω).2.2 -
        H * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError) :
    (∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      0 < (symmetricRealCharacterTable n).coeff (X n ω).1 (X n ω).2.1 (X n ω).2.2) ∧
    (∀ᵐ ω ∂μ, (fun n =>
      Real.log ((symmetricRealCharacterTable n).coeff
        (X n ω).1 (X n ω).2.1 (X n ω).2.2 : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        (3 * H / 2) * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError) ∧
    ((fun n => (symmetricRealCharacterTable n).kroneckerTV) =O[atTop]
      (fun n => (n : ℝ)⁻¹)) := by
  exact typical_kronecker_asymptotic_of_inputs symmetricRealCharacterTable X hX
    hI₁ hI₂ hI₃

end Typical

end LargestTypicalDegrees
