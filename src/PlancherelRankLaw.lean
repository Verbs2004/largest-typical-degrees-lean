/-
Actual rank-conditional Plancherel laws on the ranked Young-diagram space.

This module identifies the PMF used for Poissonization with the canonical
standard-tableau Plancherel law.  It contains no determinantal or asymptotic
assumption.
-/
import CanonicalDimensionAdapter
import PlancherelEnergySecondMoment
import PoissonizedTailAssembly

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory Real ProbabilityTheory

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees LargestTypicalDegrees.Poissonized

local instance instRankLawAllYoungDiagramsMeasurableSpace :
    MeasurableSpace AllYoungDiagrams := ⊤
local instance instRankLawAllYoungDiagramsDiscreteMeasurableSpace :
    DiscreteMeasurableSpace AllYoungDiagrams := ⟨fun _s => trivial⟩

local instance instRankLawYoungDiagramMeasurableSpace (n : ℕ) :
    MeasurableSpace (YoungDiagramOf n) := ⊤
local instance instRankLawYoungDiagramDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (YoungDiagramOf n) := ⟨fun _s => trivial⟩

local instance instRankLawPartitionMeasurableSpace (n : ℕ) :
    MeasurableSpace (Nat.Partition n) := ⊤
local instance instRankLawPartitionDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (Nat.Partition n) := ⟨fun _s => trivial⟩

/-- The rank-`n` Plancherel law, embedded in the common ranked-diagram space. -/
noncomputable def rankConditionalMeasure (n : ℕ) : Measure AllYoungDiagrams :=
  ((diagramPlancherelPMF n).map (rankToAll n)).toMeasure

instance (n : ℕ) : IsProbabilityMeasure (rankConditionalMeasure n) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- The rank-conditional diagram law is the pushforward of the canonical
partition Plancherel law by the partition/Young-diagram equivalence. -/
theorem diagramPlancherelPMF_eq_map (n : ℕ) :
    diagramPlancherelPMF n =
      (canonicalSymmetricSaxlPartitionTable n).plancherelPMF.map
        (partitionYoungDiagramEquiv n) := by
  ext μ
  rw [diagramPlancherelPMF_apply, PMF.map_apply]
  rw [tsum_eq_single ((partitionYoungDiagramEquiv n).symm μ)]
  · rw [if_pos ((partitionYoungDiagramEquiv n).apply_symm_apply μ).symm,
      PartitionRealCharacterTable.plancherelPMF_apply]
    rfl
  · intro P hP
    rw [if_neg]
    intro hμ
    apply hP
    have h := congrArg (partitionYoungDiagramEquiv n).symm hμ
    simpa using h.symm

/-- Inclusion of a partition as a ranked Young diagram. -/
def partitionToAll (n : ℕ) : Nat.Partition n → AllYoungDiagrams :=
  fun P => ⟨n, partitionYoungDiagramEquiv n P⟩

/-- The explicit partition inclusion has exactly the rank-conditional law. -/
theorem measurePreserving_partitionToAll (n : ℕ) :
    MeasurePreserving (partitionToAll n)
      (canonicalSymmetricSaxlPartitionTable n).plancherelPMF.toMeasure
      (rankConditionalMeasure n) := by
  refine ⟨Measurable.of_discrete, ?_⟩
  rw [show partitionToAll n = rankToAll n ∘ partitionYoungDiagramEquiv n from rfl,
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    PMF.toMeasure_map _ _ Measurable.of_discrete,
    ← diagramPlancherelPMF_eq_map, PMF.toMeasure_map _ _ Measurable.of_discrete]
  rfl

/-- The embedded rank-conditional law is supported at its advertised rank. -/
theorem ae_fst_rankConditionalMeasure (n : ℕ) :
    ∀ᵐ Λ ∂rankConditionalMeasure n, Λ.1 = n := by
  rw [rankConditionalMeasure, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    ae_map_iff (p := fun Λ : AllYoungDiagrams => Λ.1 = n)
      Measurable.of_discrete.aemeasurable (by trivial)]
  exact Eventually.of_forall fun _μ => rfl

/-- Poisson randomization of the embedded rank-conditional laws is definitionally
the actual Poissonized Plancherel PMF, as a measure. -/
theorem poissonMixture_rankConditionalMeasure (r : ℝ≥0) :
    poissonMixture r rankConditionalMeasure =
      (poissonizedPlancherelPMF r).toMeasure := by
  ext s hs
  rw [poissonMixture, Measure.sum_apply _ hs,
    poissonizedPlancherelPMF, PMF.toMeasure_bind_apply _ _ _ hs]
  apply tsum_congr
  intro n
  rw [Measure.smul_apply, poissonRankPMF_apply]
  rfl

end LargestTypicalDegrees.PlancherelMaya
