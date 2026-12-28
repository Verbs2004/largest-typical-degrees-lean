import GlobalNearMaximizer

/-!
# Maximal degrees and Sturmian crystallization: combined statement

This is the full first main theorem of the paper, including the maximal-degree
asymptotic, weak Sturmian crystallization, fixed-lag hook counts, and removable
corners.  It does not assert the separate entropy or Kronecker theorems.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter Asymptotics
open Set Function MeasureTheory ProbabilityTheory TopologicalSpace

namespace LargestTypicalDegrees

open RandomizedRounding

/-- **Maximal degrees and Sturmian crystallization.** -/
theorem maximal_degree_main_theorem {C : ℝ} [Fact (0 < C)] (hC : 2 ≤ C) :
    (fun n : ℕ => Real.log (maxStandardTableauDegree n : ℝ) -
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
        atTop (𝓝 (4 / Real.pi))) := by
  refine ⟨maximal_degree_asymptotic_global, ?_, ?_⟩
  · intro μ hlog
    exact exists_nearMaximizer_full_crystallization μ hC hlog
  · intro μ hlog
    exact tendsto_removableCorners_of_nearMaximizer μ hlog

end LargestTypicalDegrees
