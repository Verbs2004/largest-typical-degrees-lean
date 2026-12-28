import LargestTypicalDegreesPhase5
import HardyRamanujanIntegration

/-!
# Phase 6 conditional capstones

The Hardy--Ramanujan input is discharged by the accepted elementary proof.
The remaining Section 6 inputs are kept separate and explicit: the all-shape
Specht/standard-tableau degree identification, the global maximal-degree
asymptotic, and the standard-tableau entropy tail. None of those three inputs
is asserted here.
-/

open scoped BigOperators Topology ENNReal
open Finset Filter MeasureTheory Asymptotics

namespace LargestTypicalDegrees

/-- The remaining Section 6 inputs after Hardy--Ramanujan has been proved.
This is a proposition recording proof obligations, not an asserted theorem. -/
structure Phase6MainInputs (d H : ℝ) : Prop where
  degree_eq_standardTableau : ∀ n (P : Nat.Partition n),
    (symmetricPartitionRealCharacterTable n).table.degree
      ((symmetricPartitionRealCharacterTable n).indexEquiv.symm P) =
        standardTableauDegree P
  maximal_degree_asymptotic :
    (fun n : ℕ => Real.log (maxStandardTableauDegree n : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ)) =O[atTop]
        paperMaxDegreeError
  entropy_tail : StandardTableauEntropyTail symmetricPartitionRealCharacterTable H

/-- Reconstruct the earlier four-field interface, supplying its partition-count
field with the unconditional Hardy--Ramanujan theorem. -/
lemma Phase6MainInputs.toStandardTableauMainInputs {d H : ℝ}
    (inputs : Phase6MainInputs d H) : StandardTableauMainInputs d H where
  degree_eq_standardTableau := inputs.degree_eq_standardTableau
  maximal_degree_asymptotic := inputs.maximal_degree_asymptotic
  hardy_ramanujan := hardy_ramanujan_log_partitionCount
  entropy_tail := inputs.entropy_tail

/-- The maximal-Kronecker reduction in the standard-tableau model, with only
the degree identification and global maximum estimate left as hypotheses. -/
theorem maximal_kronecker_asymptotic_symmetric_of_phase6_standardTableau {d : ℝ}
    (hdeg : ∀ n (P : Nat.Partition n),
      (symmetricPartitionRealCharacterTable n).table.degree
        ((symmetricPartitionRealCharacterTable n).indexEquiv.symm P) =
          standardTableauDegree P)
    (hM : (fun n : ℕ => Real.log (maxStandardTableauDegree n : ℝ) -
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
  exact maximal_kronecker_asymptotic_symmetric_of_standardTableau_inputs
    hdeg hM hardy_ramanujan_log_partitionCount

/-- The Wedderburn-table maximal-degree asymptotic from the three remaining
Phase 6 inputs. The entropy field is not used in the proof of this component;
it is present because the structure packages the common Section 6 inputs. -/
theorem maximal_degree_asymptotic_of_phase6MainInputs {d H : ℝ}
    (inputs : Phase6MainInputs d H) :
    (fun n : ℕ => Real.log ((symmetricRealCharacterTable n).maxDegree : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ)) =O[atTop]
        paperMaxDegreeError := by
  exact maximal_degree_asymptotic_of_standardTableauMainInputs
    inputs.toStandardTableauMainInputs

/-- The strong Plancherel entropy law from the three remaining Phase 6 inputs.
The maximum field is not used in the proof of this component. -/
theorem almostSurePlancherelEntropy_of_phase6MainInputs {d H : ℝ}
    (inputs : Phase6MainInputs d H) :
    AlmostSurePlancherelEntropy.{u, 0}
      (fun n => (symmetricPartitionIndexedTable n).table) H := by
  exact almostSurePlancherelEntropy_of_standardTableauMainInputs
    inputs.toStandardTableauMainInputs

section Phase6FinalCombinedAssembly

universe u

variable {Ω : Type u} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (X : ∀ n, Ω → Nat.Partition n × Nat.Partition n × Nat.Partition n)
variable [∀ n, MeasurableSpace (Nat.Partition n)]
variable [∀ n, MeasurableSingletonClass (Nat.Partition n)]

local instance instPhase6PartitionMeasurableSpace (n : ℕ) :
    MeasurableSpace (symmetricPartitionIndexedTable n).table.Index :=
  inferInstanceAs (MeasurableSpace (Nat.Partition n))

local instance instPhase6PartitionMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (symmetricPartitionIndexedTable n).table.Index :=
  inferInstanceAs (MeasurableSingletonClass (Nat.Partition n))

/-- Combined maximal and typical Kronecker assembly with Hardy--Ramanujan
discharged. This theorem remains conditional on all three fields of
`Phase6MainInputs`; it is not an unconditional main-theorem claim. -/
theorem kronecker_asymptotic_of_phase6MainInputs {d H : ℝ}
    (inputs : Phase6MainInputs d H)
    (hX : ∀ n, MeasurePreserving (X n) μ
      (symmetricPartitionIndexedTable n).table.plancherelPMF.toMeasure) :
    ((∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log ((symmetricPartitionIndexedTable n).table.maxCoeff : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) - d * Real.sqrt (n : ℝ) +
          C * paperMaxDegreeError n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) -
          (2 * d + Real.pi / Real.sqrt 6) * Real.sqrt (n : ℝ) - ε * Real.sqrt (n : ℝ) ≤
        Real.log ((symmetricPartitionIndexedTable n).table.maxCoeff : ℝ))) ∧
    ((∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      0 < (symmetricPartitionIndexedTable n).table.coeff
        (X n ω).1 (X n ω).2.1 (X n ω).2.2) ∧
    (∀ᵐ ω ∂μ, (fun n =>
      Real.log ((symmetricPartitionIndexedTable n).table.coeff
        (X n ω).1 (X n ω).2.1 (X n ω).2.2 : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        (3 * H / 2) * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError) ∧
    ((fun n => (symmetricPartitionIndexedTable n).table.kroneckerTV) =O[atTop]
      (fun n => (n : ℝ)⁻¹))) := by
  exact kronecker_asymptotic_of_standardTableauMainInputs X
    inputs.toStandardTableauMainInputs hX

end Phase6FinalCombinedAssembly

end LargestTypicalDegrees
