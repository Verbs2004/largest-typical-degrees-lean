/-
Two-sided Hoeffding concentration for finite independent families.

This is a proved special case relevant to sums of independent Bernoulli
variables.  It is not the variance-sensitive Bernstein inequality, nor the
Pemantle--Peres strong-Rayleigh theorem needed for the full entropy argument.
-/
import Mathlib

open scoped BigOperators Topology
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

/-- One-sided Hoeffding bound for the centered sum of independent variables
with prescribed almost-sure ranges. -/
theorem measureReal_sum_sub_le_exp_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (a b : ι → ℝ)
    (h_indep : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ (∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ ω, X i ω ∂μ} ≤
      Real.exp (-ε^2 /
        (2 * ↑(∑ i ∈ s, ((‖b i - a i‖₊ / 2)^2 : NNReal)))) := by
  let m : ι → ℝ := fun i => ∫ ω, X i ω ∂μ
  let Y : ι → Ω → ℝ := fun i ω => X i ω - m i
  let c : ι → NNReal := fun i => (‖b i - a i‖₊ / 2)^2
  have h_indepY : iIndepFun Y μ := by
    simpa only [Y, Function.comp_def] using
      h_indep.comp (fun i x => x - m i) (fun i => measurable_id.sub_const (m i))
  have hsubG : ∀ i ∈ s, HasSubgaussianMGF (Y i) (c i) μ := by
    intro i hi
    exact hasSubgaussianMGF_of_mem_Icc (hmeas i) (hb i)
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    h_indepY hsubG hε
  simpa only [Y, m, c, Finset.sum_sub_distrib] using htail

/-- Two-sided Hoeffding bound for a finite sum of independent bounded real
variables, with the exact sub-Gaussian parameters supplied by Hoeffding's
lemma. -/
theorem measureReal_abs_sum_sub_le_exp_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) (a b : ι → ℝ)
    (h_indep : iIndepFun X μ) (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ ω, X i ω ∂μ|} ≤
      2 * Real.exp (-ε^2 /
        (2 * ↑(∑ i ∈ s, ((‖b i - a i‖₊ / 2)^2 : NNReal)))) := by
  let m : ι → ℝ := fun i => ∫ ω, X i ω ∂μ
  let Y : ι → Ω → ℝ := fun i ω => X i ω - m i
  let c : ι → NNReal := fun i => (‖b i - a i‖₊ / 2)^2
  have h_indepY : iIndepFun Y μ := by
    simpa only [Y, Function.comp_def] using
      h_indep.comp (fun i x => x - m i) (fun i => measurable_id.sub_const (m i))
  have hsubG : ∀ i ∈ s, HasSubgaussianMGF (Y i) (c i) μ := by
    intro i hi
    exact hasSubgaussianMGF_of_mem_Icc (hmeas i) (hb i)
  have hupper := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    h_indepY hsubG hε
  have h_indepNeg : iIndepFun (fun i ω => -Y i ω) μ := by
    simpa only [Function.comp_def] using
      h_indepY.comp (fun _ x => -x) (fun _ => measurable_id.neg)
  have hsubNeg : ∀ i ∈ s, HasSubgaussianMGF (fun ω => -Y i ω) (c i) μ := by
    intro i hi
    have h := (hsubG i hi).neg
    change HasSubgaussianMGF (fun ω => -(Y i ω)) (c i) μ at h
    exact h
  have hlower := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    h_indepNeg hsubNeg hε
  have hset : {ω | ε ≤ |(∑ i ∈ s, X i ω) - ∑ i ∈ s, m i|} =
      {ω | ε ≤ ∑ i ∈ s, Y i ω} ∪ {ω | ε ≤ ∑ i ∈ s, -Y i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    have hsum : (∑ i ∈ s, Y i ω) = (∑ i ∈ s, X i ω) - ∑ i ∈ s, m i := by
      simp only [Y, Finset.sum_sub_distrib]
    rw [← hsum]
    constructor
    · intro h
      rcases le_total 0 (∑ i ∈ s, Y i ω) with hnonneg | hnonpos
      · left
        rwa [abs_of_nonneg hnonneg] at h
      · right
        rw [abs_of_nonpos hnonpos] at h
        rw [Finset.sum_neg_distrib]
        exact h
    · rintro (h | h)
      · exact h.trans (le_abs_self _)
      · rw [Finset.sum_neg_distrib] at h
        exact h.trans (neg_le_abs _)
  change μ.real {ω | ε ≤ |(∑ i ∈ s, X i ω) - ∑ i ∈ s, m i|} ≤ _
  rw [hset]
  calc
    μ.real ({ω | ε ≤ ∑ i ∈ s, Y i ω} ∪ {ω | ε ≤ ∑ i ∈ s, -Y i ω}) ≤
        μ.real {ω | ε ≤ ∑ i ∈ s, Y i ω} + μ.real {ω | ε ≤ ∑ i ∈ s, -Y i ω} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-ε^2 / (2 * ↑(∑ i ∈ s, c i))) +
        Real.exp (-ε^2 / (2 * ↑(∑ i ∈ s, c i))) := add_le_add hupper hlower
    _ = 2 * Real.exp (-ε^2 / (2 * ↑(∑ i ∈ s, c i))) := by ring

/-- Two-sided Hoeffding bound for independent `[0,1]`-valued variables.  In
particular this applies to independent Bernoulli interval counts. -/
theorem measureReal_abs_sum_sub_le_exp_unitInterval_of_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (h_indep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ ω, X i ω ∂μ|} ≤
      2 * Real.exp (-ε^2 / (2 * ((s.card : ℝ) / 4))) := by
  have h := measureReal_abs_sum_sub_le_exp_of_iIndepFun X (fun _ => 0) (fun _ => 1)
    h_indep hmeas hb s hε
  convert h using 1
  norm_num [nsmul_eq_mul]
  ring

end LargestTypicalDegrees.Concentration
