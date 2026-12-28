import SpechtStandardBasis
import CanonicalSaxlDimensionInterface
import FinalIntegration
import HardyRamanujanIntegration

/-! Canonical Specht-labelled degree adapter, keeping analytic inputs explicit. -/

open scoped BigOperators Topology ENNReal
open Finset Filter MeasureTheory Asymptotics

namespace LargestTypicalDegrees

/-- The all-shape dimension formula is now proved by the standard-polytabloid
basis and the two squared-sum identities. -/
theorem acceptedSaxlDimensionFormula_proved (n : ℕ) :
    AcceptedSaxlDimensionFormula n := by
  intro P
  exact (partitionStandardTableauCount_eq_finrank_acceptedSaxl P).symm

/-- Degrees of the canonical Specht-labelled character table are exactly the
standard-tableau degrees. -/
theorem canonicalSymmetricSaxlPartitionTable_degree_eq_standardTableau
    {n : ℕ} (P : Nat.Partition n) :
    (canonicalSymmetricSaxlPartitionTable n).table.degree
      ((canonicalSymmetricSaxlPartitionTable n).indexEquiv.symm P) =
        standardTableauDegree P := by
  rw [canonicalSymmetricSaxlPartitionTable_indexEquiv]
  change Module.finrank ℂ (OAI.Saxl.Specht (acceptedSaxlTableau P)) =
    StandardYoungTableau.count (partitionYoungDiagramEquiv n P).1
  exact (partitionStandardTableauCount_eq_finrank_acceptedSaxl P).symm

/-- The remaining analytic inputs for the canonical table. Unlike the old
interface, no arbitrary Wedderburn partition relabelling is hidden here. -/
structure CanonicalMainInputs (d H : ℝ) : Prop where
  maximal_degree_asymptotic :
    (fun n : ℕ => Real.log (maxStandardTableauDegree n : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ)) =O[atTop]
        paperMaxDegreeError
  entropy_tail : StandardTableauEntropyTail canonicalSymmetricSaxlPartitionTable H

/-- Canonical-table maximal degrees, conditional only on the global analytic
estimate. -/
theorem maximal_degree_asymptotic_of_canonicalMainInputs {d H : ℝ}
    (inputs : CanonicalMainInputs d H) :
    (fun n : ℕ => Real.log ((canonicalSymmetricSaxlPartitionTable n).table.maxDegree : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + d * Real.sqrt (n : ℝ)) =O[atTop]
        paperMaxDegreeError := by
  exact maximal_degree_asymptotic_of_standardTableau
    canonicalSymmetricSaxlPartitionTable
    (fun _ P => canonicalSymmetricSaxlPartitionTable_degree_eq_standardTableau P)
    inputs.maximal_degree_asymptotic

/-- Canonical-table almost-sure entropy, conditional only on the marginal
entropy tail. -/
theorem almostSurePlancherelEntropy_of_canonicalMainInputs {d H : ℝ}
    (inputs : CanonicalMainInputs d H) :
    AlmostSurePlancherelEntropy.{u, 0}
      (fun n => (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table) H := by
  exact almostSurePlancherelEntropy_partitionIndexed_of_tableau_tail
    canonicalSymmetricSaxlPartitionTable
    (fun _ P => canonicalSymmetricSaxlPartitionTable_degree_eq_standardTableau P)
    inputs.entropy_tail

/-- Canonical-table maximal Kronecker bounds. Hardy--Ramanujan and the degree
identification are proved; the global maximal-degree estimate remains explicit. -/
theorem maximal_kronecker_asymptotic_of_canonicalMainInputs {d H : ℝ}
    (inputs : CanonicalMainInputs d H) :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log ((canonicalSymmetricSaxlPartitionTable n).table.maxCoeff : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) - d * Real.sqrt (n : ℝ) +
          C * paperMaxDegreeError n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) -
          (2 * d + Real.pi / Real.sqrt 6) * Real.sqrt (n : ℝ) - ε * Real.sqrt (n : ℝ) ≤
        Real.log ((canonicalSymmetricSaxlPartitionTable n).table.maxCoeff : ℝ)) := by
  exact PartitionRealCharacterTable.maximal_kronecker_asymptotic_of_maxDegree
    canonicalSymmetricSaxlPartitionTable
    (maximal_degree_asymptotic_of_canonicalMainInputs inputs)

section CanonicalFinalAssembly

universe u

variable {Ω : Type u} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (X : ∀ n, Ω → Nat.Partition n × Nat.Partition n × Nat.Partition n)
variable [∀ n, MeasurableSpace (Nat.Partition n)]
variable [∀ n, MeasurableSingletonClass (Nat.Partition n)]

local instance instCanonicalPartitionMeasurableSpace (n : ℕ) :
    MeasurableSpace (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.Index :=
  inferInstanceAs (MeasurableSpace (Nat.Partition n))

local instance instCanonicalPartitionMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.Index :=
  inferInstanceAs (MeasurableSingletonClass (Nat.Partition n))

/-- The complete Kronecker assembly for the actual canonical Specht labels.
Only the global maximum estimate and marginal entropy tail remain as inputs. -/
theorem kronecker_asymptotic_of_canonicalMainInputs {d H : ℝ}
    (inputs : CanonicalMainInputs d H)
    (hX : ∀ n, MeasurePreserving (X n) μ
      (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.plancherelPMF.toMeasure) :
    ((∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log ((canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.maxCoeff : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) - d * Real.sqrt (n : ℝ) +
          C * paperMaxDegreeError n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) -
          (2 * d + Real.pi / Real.sqrt 6) * Real.sqrt (n : ℝ) - ε * Real.sqrt (n : ℝ) ≤
        Real.log ((canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.maxCoeff : ℝ))) ∧
    ((∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      0 < (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.coeff
        (X n ω).1 (X n ω).2.1 (X n ω).2.2) ∧
    (∀ᵐ ω ∂μ, (fun n =>
      Real.log ((canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.coeff
        (X n ω).1 (X n ω).2.1 (X n ω).2.2 : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        (3 * H / 2) * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError) ∧
    ((fun n => (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.kroneckerTV) =O[atTop]
      (fun n => (n : ℝ)⁻¹))) := by
  constructor
  · simpa only [PartitionRealCharacterTable.partitionIndexed_maxCoeff] using
      maximal_kronecker_asymptotic_of_canonicalMainInputs inputs
  · exact typical_kronecker_asymptotic_of_entropy_law
      (fun n => (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table) X hX
      (almostSurePlancherelEntropy_of_canonicalMainInputs inputs)

end CanonicalFinalAssembly

#print axioms LargestTypicalDegrees.acceptedSaxlDimensionFormula_proved
#print axioms LargestTypicalDegrees.canonicalSymmetricSaxlPartitionTable_degree_eq_standardTableau
#print axioms LargestTypicalDegrees.maximal_degree_asymptotic_of_canonicalMainInputs
#print axioms LargestTypicalDegrees.almostSurePlancherelEntropy_of_canonicalMainInputs
#print axioms LargestTypicalDegrees.maximal_kronecker_asymptotic_of_canonicalMainInputs
#print axioms LargestTypicalDegrees.kronecker_asymptotic_of_canonicalMainInputs

end LargestTypicalDegrees
