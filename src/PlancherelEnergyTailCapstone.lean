/-
Conditional Section-6 assembly from the actual Poissonized energy tail.

The maximal-degree and maximal-Kronecker inputs are the accepted unconditional
global theorems.  The only hypothesis here is the explicit paper-shaped energy
concentration estimate.  This is not a claim that the energy theorem, or the
paper's three main theorems, has been completed.
-/
import PlancherelEntropyDePoissonization
import GlobalMaximum

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory Real ProbabilityTheory Asymptotics

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees LargestTypicalDegrees.Poissonized

local instance instEnergyCapstoneAllYoungDiagramsMeasurableSpace :
    MeasurableSpace AllYoungDiagrams := ⊤
local instance instEnergyCapstoneAllYoungDiagramsDiscreteMeasurableSpace :
    DiscreteMeasurableSpace AllYoungDiagrams := ⟨fun _s => trivial⟩

universe u

section EnergyTailCapstone

variable {Ω : Type u} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (X : ∀ n, Ω → Nat.Partition n × Nat.Partition n × Nat.Partition n)
variable [∀ n, MeasurableSpace (Nat.Partition n)]
variable [∀ n, MeasurableSingletonClass (Nat.Partition n)]

local instance instEnergyCapstonePartitionIndexedMeasurableSpace (n : ℕ) :
    MeasurableSpace (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.Index :=
  inferInstanceAs (MeasurableSpace (Nat.Partition n))
local instance instEnergyCapstonePartitionIndexedMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass
      (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.Index :=
  inferInstanceAs (MeasurableSingletonClass (Nat.Partition n))

/-- Maximal and typical Kronecker asymptotics for the canonical actual character
table, with the actual Poissonized energy tail as the only remaining analytic
input.  The three Plancherel marginals may be coupled arbitrarily across ranks. -/
theorem kronecker_asymptotic_of_paper_poissonized_energy_bound
    (hX : ∀ n, MeasurePreserving (X n) μ
      (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.plancherelPMF.toMeasure)
    {H c A D : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hbound : ∀ n : ℕ,
      (poissonizedPlancherelPMF (n + 1 : ℝ≥0)).toMeasure.real
        (rankedEnergyBad H (n + 1)) ≤
        A * Real.exp (-c * (Real.log (Real.sqrt (((n + 1 : ℕ) : ℝ)) + 2)) ^ 2) +
          D / (Real.sqrt (((n + 1 : ℕ) : ℝ))) ^ 10) :
    ((∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log ((canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.maxCoeff : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) -
          maximalDegreeConstant * Real.sqrt (n : ℝ) + C * paperMaxDegreeError n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) -
          (2 * maximalDegreeConstant + Real.pi / Real.sqrt 6) * Real.sqrt (n : ℝ) -
            ε * Real.sqrt (n : ℝ) ≤
        Real.log ((canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.maxCoeff : ℝ))) ∧
    ((∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      0 < (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.coeff
        (X n ω).1 (X n ω).2.1 (X n ω).2.2) ∧
    (∀ᵐ ω ∂μ, (fun n =>
      Real.log ((canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.coeff
        (X n ω).1 (X n ω).2.1 (X n ω).2.2 : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        (3 * H / 2) * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError) ∧
    ((fun n => (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.kroneckerTV) =O[atTop]
      (fun n => (n : ℝ)⁻¹))) := by
  exact kronecker_asymptotic_of_canonicalMainInputs X
    (canonicalMainInputs_of_entropy_global
      (standardTableauEntropyTail_of_paper_poissonized_energy_bound hc hA hD hbound)) hX

end EnergyTailCapstone

end LargestTypicalDegrees.PlancherelMaya
