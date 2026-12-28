/-
One-sided Gaussian concentration from the accepted one-step conditional cover.
-/
import CoveringConcentration

open scoped BigOperators Topology NNReal ENNReal
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase7

open LargestTypicalDegrees.Concentration

/-- One-sided concentration from one-step conditional couplings. -/
theorem measureReal_condExp_terminal_sub_initial_le_exp_of_cover
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) {r : ℝ} (hr : 0 ≤ r)
    (hcover : OneStepConditionalCover μ ℱ f r)
    (n : ℕ) (m : ℝ)
    (hinitial : μ[f | ℱ 0] =ᵐ[μ] fun _ => m)
    (hterminal : μ[f | ℱ n] =ᵐ[μ] f)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ f ω - m} ≤
      Real.exp (-ε ^ 2 / (2 * r ^ 2 * n)) := by
  let M : ℕ → Ω → ℝ := fun i => μ[f | ℱ i]
  have hM : Martingale M ℱ μ := martingale_condExp f ℱ μ
  have hbound : ∀ i, ∀ᵐ ω ∂μ, |M (i + 1) ω - M i ω| ≤ r := by
    intro i
    exact ae_abs_condExp_succ_sub_le_of_oneStepConditionalCover hf hB hcover i
  have htail := measureReal_martingale_sub_initial_le_exp hM hr hbound n hε
  have hset : {ω | ε ≤ M n ω - M 0 ω} =ᵐ[μ] {ω | ε ≤ f ω - m} := by
    filter_upwards [hinitial, hterminal] with ω h0 hn
    apply propext
    change (ε ≤ M n ω - M 0 ω ↔ ε ≤ f ω - m)
    dsimp only [M]
    rw [h0, hn]
  calc
    μ.real {ω | ε ≤ f ω - m} = μ.real {ω | ε ≤ M n ω - M 0 ω} :=
      measureReal_congr hset.symm
    _ ≤ Real.exp (-ε ^ 2 / (2 * r ^ 2 * n)) := htail

/-- Unit-Lipschitz/two-coordinate covering, with denominator `8n`. -/
theorem measureReal_condExp_terminal_sub_initial_le_exp_of_cover_two
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (hcover : OneStepConditionalCover μ ℱ f 2)
    (n : ℕ) (m : ℝ)
    (hinitial : μ[f | ℱ 0] =ᵐ[μ] fun _ => m)
    (hterminal : μ[f | ℱ n] =ᵐ[μ] f)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ f ω - m} ≤ Real.exp (-ε ^ 2 / (8 * n)) := by
  have h := measureReal_condExp_terminal_sub_initial_le_exp_of_cover
    hf hB (by norm_num : (0 : ℝ) ≤ 2) hcover n m hinitial hterminal hε
  have hden : (2 : ℝ) * (2 : ℝ) ^ 2 * (n : ℝ) = 8 * n := by ring
  rw [← hden]
  exact h

end LargestTypicalDegrees.Concentration.Phase7
