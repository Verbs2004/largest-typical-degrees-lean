import BesselLagFourierIdentity
import PaperMeanAssembly
import GlobalMainTheorem
import PaperMaximalDegree
import ArcsineRoundedPartition

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory Real ProbabilityTheory Asymptotics

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.Poissonized
open LargestTypicalDegrees.PlancherelMaya

/-- A nonnegative constant for the now-unconditional Poissonized mean bound. -/
noncomputable def paperMeanConst : ℝ :=
  Classical.choose (exists_paperMeanErrorBound_of_fourier_inputs
    (fun s => LargestTypicalDegrees.besselCorrelationFourierInput s))

lemma paperMeanConst_nonneg : 0 ≤ paperMeanConst :=
  (Classical.choose_spec (exists_paperMeanErrorBound_of_fourier_inputs
    (fun s => LargestTypicalDegrees.besselCorrelationFourierInput s))).1

/-- The actual Poissonized Plancherel energy has the paper's leading mean and
logarithm-squared error. -/
theorem paperMeanErrorBound :
    PaperMeanErrorBound sineEntropyConstant paperMeanConst :=
  (Classical.choose_spec (exists_paperMeanErrorBound_of_fourier_inputs
    (fun s => LargestTypicalDegrees.besselCorrelationFourierInput s))).2

/-- The summable standard-tableau entropy tail at the paper's constant `H`. -/
theorem paper_standardTableauEntropyTail :
    StandardTableauEntropyTail canonicalSymmetricSaxlPartitionTable
      sineEntropyConstant :=
  standardTableauEntropyTail_of_paperMeanError
    paperMeanConst_nonneg paperMeanErrorBound

/-- **Almost-sure Plancherel entropy**, under an arbitrary coupling of the
rank-wise Plancherel marginals. -/
theorem paper_almost_sure_plancherel_entropy :
    AlmostSurePlancherelEntropy.{u, 0}
      (fun n => (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table)
      sineEntropyConstant :=
  almostSurePlancherelEntropy_of_paperMeanError
    paperMeanConst_nonneg paperMeanErrorBound

/-- All analytic inputs for the canonical Specht-labelled main theorems. -/
theorem paper_canonicalMainInputs :
    CanonicalMainInputs maximalDegreeConstant sineEntropyConstant :=
  canonicalMainInputs_of_paperMeanError
    paperMeanConst_nonneg paperMeanErrorBound

end LargestTypicalDegrees.Concentration

namespace LargestTypicalDegrees

open Concentration RandomizedRounding

/-- **Maximal degrees and Sturmian crystallization**, including the explicit
single-threshold rounded partition and its unit interval discrepancy. -/
theorem paper_maximal_degrees_and_sturmian {C : ℝ} [Fact (0 < C)] (hC : 2 ≤ C) :
    ((fun n : ℕ => Real.log (maxStandardTableauDegree n : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        maximalDegreeConstant * Real.sqrt (n : ℝ)) =O[atTop]
      paperMaxDegreeError ∧
    (∀ μ : ∀ n : ℕ, YoungDiagramOf n,
      (fun n => Real.log (maxStandardTableauDegree n : ℝ) -
        Real.log (StandardYoungTableau.count (μ n).1 : ℝ)) =o[atTop] arcsineScale →
      ∃ ν : ProbabilityMeasure (LocalPosition C × BinaryConfiguration),
        (Tendsto (fun n => centralEmpiricalLaw C (eta (μ n).1)
            (centralRadius C n) (arcsineScale n) (centralRadius_pos C n)) atTop (𝓝 ν) ∧
          (ν : Measure (LocalPosition C × BinaryConfiguration)).fst = localUniformMeasure C ∧
          ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
            (ν : Measure (LocalPosition C × BinaryConfiguration)).condKernel x =
              sturmBinaryLaw (arcsineDensity x)) ∧
        ∀ k : ℕ, Tendsto (fun n => (hookCount (μ n).1 k : ℝ) / arcsineScale n)
          atTop (𝓝 (globalHookLimit k))) ∧
    (∀ μ : ∀ n : ℕ, YoungDiagramOf n,
      (fun n => Real.log (maxStandardTableauDegree n : ℝ) -
        Real.log (StandardYoungTableau.count (μ n).1 : ℝ)) =o[atTop] arcsineScale →
      Tendsto (fun n => (hookCount (μ n).1 1 : ℝ) / arcsineScale n)
        atTop (𝓝 (4 / Real.pi)))) ∧
    (∃ D : ℝ, ∀ᶠ n : ℕ in atTop, ∀ hn : 1 ≤ n,
      ‖Real.log (standardTableauDegree (arcsineRoundedPartition hn) : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
          maximalDegreeConstant * arcsineScale n‖ ≤
        D * (n : ℝ) ^ ((1 : ℝ) / 4)) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n) (h : ℕ) (a : ℤ),
      |(integerWindowCount (arcsineRoundedEta n) a h : ℝ) -
        arcsineWindowMean (arcsineScale n) h a| ≤ 1) := by
  exact ⟨maximal_degree_main_theorem hC,
    roundedPartition_degree_asymptotic_quarter,
    fun hn h a => abs_arcsineRoundedWindowCount_sub_mean_le_one hn h a⟩

end LargestTypicalDegrees

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees

universe u

section PaperTypicalKronecker

variable {Ω : Type u} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (X : ∀ n, Ω → Nat.Partition n × Nat.Partition n × Nat.Partition n)
variable [∀ n, MeasurableSpace (Nat.Partition n)]
variable [∀ n, MeasurableSingletonClass (Nat.Partition n)]

local instance instFinalPaperPartitionMeasurableSpace (n : ℕ) :
    MeasurableSpace (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.Index :=
  inferInstanceAs (MeasurableSpace (Nat.Partition n))
local instance instFinalPaperPartitionMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass
      (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.Index :=
  inferInstanceAs (MeasurableSingletonClass (Nat.Partition n))

/-- **Maximal and typical Kronecker coefficients**, for canonical Specht
labels and arbitrarily coupled Plancherel triples. -/
theorem paper_kronecker_asymptotic
    (hX : ∀ n, MeasurePreserving (X n) μ
      (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.plancherelPMF.toMeasure) :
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
        (3 * sineEntropyConstant / 2) * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError) ∧
    ((fun n => (canonicalSymmetricSaxlPartitionTable n).partitionIndexed.table.kroneckerTV) =O[atTop]
      (fun n => (n : ℝ)⁻¹))) := by
  exact kronecker_asymptotic_of_paperMeanError X hX
    paperMeanConst_nonneg paperMeanErrorBound

end PaperTypicalKronecker

end LargestTypicalDegrees.Concentration
