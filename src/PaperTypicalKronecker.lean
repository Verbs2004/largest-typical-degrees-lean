/-
Canonical typical-Kronecker assembly from the explicitly named mean hypothesis.
-/
import PaperEnergyTail

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory Real ProbabilityTheory Asymptotics

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.Poissonized
open LargestTypicalDegrees.PlancherelMaya

/-- Canonical analytic inputs: the global maximal-degree part is already
unconditional, while the entropy tail uses only `PaperMeanErrorBound`. -/
theorem canonicalMainInputs_of_paperMeanError
    {H meanConst : ℝ} (hmeanConst : 0 ≤ meanConst)
    (hmean : PaperMeanErrorBound H meanConst) :
    CanonicalMainInputs maximalDegreeConstant H := by
  exact canonicalMainInputs_of_entropy_global
    (standardTableauEntropyTail_of_paperMeanError hmeanConst hmean)

universe u

section CanonicalTypicalKronecker

variable {Ω : Type u} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (X : ∀ n, Ω → Nat.Partition n × Nat.Partition n × Nat.Partition n)
variable [∀ n, MeasurableSpace (Nat.Partition n)]
variable [∀ n, MeasurableSingletonClass (Nat.Partition n)]

local instance instPaperTypicalPartitionIndexedMeasurableSpace (n : ℕ) :
    MeasurableSpace (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.Index :=
  inferInstanceAs (MeasurableSpace (Nat.Partition n))
local instance instPaperTypicalPartitionIndexedMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass
      (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.Index :=
  inferInstanceAs (MeasurableSingletonClass (Nat.Partition n))

/-- Canonical maximal and typical Kronecker asymptotics from the explicit mean
error bound.  The three Plancherel marginals may be coupled arbitrarily. -/
theorem kronecker_asymptotic_of_paperMeanError
    (hX : ∀ n, MeasurePreserving (X n) μ
      (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.plancherelPMF.toMeasure)
    {H meanConst : ℝ} (hmeanConst : 0 ≤ meanConst)
    (hmean : PaperMeanErrorBound H meanConst) :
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
  obtain ⟨c, A, D, hc, hA, hD, hbound⟩ :=
    exists_paper_poissonized_energy_bound_of_meanError hmeanConst hmean
  exact kronecker_asymptotic_of_paper_poissonized_energy_bound X hX hc hA hD hbound

end CanonicalTypicalKronecker

end LargestTypicalDegrees.Concentration
