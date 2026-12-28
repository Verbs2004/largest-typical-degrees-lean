import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Compactness tools for empirical probability laws

The results here concern weak convergence in `ProbabilityMeasure`. They do
not assume that a candidate limit is already known to be a weak limit.
-/

noncomputable section

open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal

namespace LargestTypicalDegrees

/-- On a compact metrizable Borel space, every sequence of probability laws
has a weakly convergent subsequence. -/
theorem exists_subseq_tendsto_probabilityMeasure
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [PseudoMetrizableSpace Ω] [T2Space Ω] [SeparableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
    (μ : ℕ → ProbabilityMeasure Ω) :
    ∃ (ν : ProbabilityMeasure Ω) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  have hseq : IsSeqCompact (Set.univ : Set (ProbabilityMeasure Ω)) :=
    isCompact_univ.isSeqCompact
  obtain ⟨ν, -, φ, hφ, hlim⟩ :=
    hseq.subseq_of_frequently_in (x := μ) (Frequently.of_forall (fun _ => Set.mem_univ _))
  exact ⟨ν, φ, hφ, hlim⟩

/-- A sequence of probability laws on a compact space converges to `ν₀` if
that is the only possible limit of a convergent subsequence. -/
theorem tendsto_probabilityMeasure_of_subseq_eq
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [PseudoMetrizableSpace Ω] [T2Space Ω] [SeparableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
    (μ : ℕ → ProbabilityMeasure Ω) (ν₀ : ProbabilityMeasure Ω)
    (hunique : ∀ (φ : ℕ → ℕ) (ν : ProbabilityMeasure Ω),
      (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (μ ∘ φ ∘ ψ) atTop (𝓝 ν)) → ν = ν₀) :
    Tendsto μ atTop (𝓝 ν₀) := by
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨ν, ψ, hψ, hlim⟩ := exists_subseq_tendsto_probabilityMeasure (μ ∘ φ)
  have hν : ν = ν₀ := by
    apply hunique φ ν
    exact ⟨ψ, hψ, hlim⟩
  rw [hν] at hlim
  exact ⟨ψ, hlim⟩

/-- If an open event has probability tending to zero along a weakly convergent
sequence, then it has probability zero in the limit. -/
theorem measure_open_eq_zero_of_tendsto
    {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [HasOuterApproxClosed Ω] [OpensMeasurableSpace Ω]
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {μ : ι → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω}
    (hμν : Tendsto μ l (𝓝 ν)) {G : Set Ω} (hG : IsOpen G)
    (hzero : Tendsto (fun i => (μ i : Measure Ω) G) l (𝓝 0)) :
    (ν : Measure Ω) G = 0 := by
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμν hG
  rw [hzero.liminf_eq] at hle
  exact bot_unique hle

/-- Clopen cylinder probabilities converge along every weakly convergent
sequence of probability laws. -/
theorem tendsto_measure_clopen
    {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [HasOuterApproxClosed Ω] [OpensMeasurableSpace Ω]
    {l : Filter ι} {μ : ι → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω}
    (hμν : Tendsto μ l (𝓝 ν)) {E : Set Ω} (hE : IsClopen E) :
    Tendsto (fun i => (μ i : Measure Ω) E) l (𝓝 ((ν : Measure Ω) E)) := by
  exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμν
    (by simp [hE.frontier_eq])

end LargestTypicalDegrees
