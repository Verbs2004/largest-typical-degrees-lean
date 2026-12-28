import GlobalNearMaximizer

/-!
# Explicit rounded-partition estimate for the maximal-degree theorem

The actual threshold-rounded partition has the stronger `n^(1/4)` error
required by Theorem 1(1).  The statement is eventually quantified over the
positive-rank proof needed by the dependent partition constructor.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter Asymptotics

namespace LargestTypicalDegrees

open RandomizedRounding

/-- **The explicit rounded partition has the paper's quarter-root error. -/
theorem roundedPartition_degree_asymptotic_quarter :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ hn : 1 ≤ n,
      ‖Real.log (standardTableauDegree (arcsineRoundedPartition hn) : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
          maximalDegreeConstant * arcsineScale n‖ ≤
        C * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  let C := 293 + 2 * uniformFirstVariationBound
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 16] with n hn hn1
  have H := abs_tableauInformation_arcsineRoundedYoungDiagram_sub_main_le_quarter hn1 hn
  have hcount : StandardYoungTableau.count (arcsineRoundedYoungDiagram hn1) =
      standardTableauDegree (arcsineRoundedPartition hn1) :=
    (standardTableauDegree_arcsineRoundedPartition hn1).symm
  have hexpr : Real.log (standardTableauDegree (arcsineRoundedPartition hn1) : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        maximalDegreeConstant * arcsineScale n =
      -(tableauInformation (arcsineRoundedYoungDiagram hn1) -
        2 * maximalDegreeConstant * arcsineScale n) / 2 := by
    unfold tableauInformation
    rw [card_arcsineRoundedYoungDiagram hn1, hcount]
    ring
  have hC : 0 ≤ C := by
    dsimp [C]
    have := uniformFirstVariationBound_nonneg
    positivity
  have hroot : 0 ≤ √(arcsineScale n) := Real.sqrt_nonneg _
  have hbound : 0 ≤ C * √(arcsineScale n) := mul_nonneg hC hroot
  rw [Real.norm_eq_abs, hexpr, abs_div, abs_neg]
  norm_num only [abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [← sqrt_arcsineScale_eq_quarter]
  change |tableauInformation (arcsineRoundedYoungDiagram hn1) -
    2 * maximalDegreeConstant * arcsineScale n| / 2 ≤ C * √(arcsineScale n)
  dsimp [C] at H hbound ⊢
  nlinarith

end LargestTypicalDegrees
