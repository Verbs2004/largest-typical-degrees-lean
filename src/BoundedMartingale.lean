/-
Azuma--Hoeffding concentration for martingales with bounded increments.

Mathlib already has the conditional sub-Gaussian induction.  This file supplies
the missing bounded-increment interface: conditional Hoeffding is applied to
the regular conditional kernels, and the result is then packaged directly for
martingales.  No strong-Rayleigh or independence assumption is used here.
-/
import Mathlib

open scoped BigOperators Topology NNReal ENNReal
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

/-- Conditional Hoeffding's lemma for a bounded random variable whose
conditional expectation vanishes.  The sub-Gaussian parameter is exactly the
one from the unconditional Hoeffding lemma. -/
lemma hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero
    {Ω : Type*} {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (hm : m ≤ mΩ)
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ] {X : Ω → ℝ} {a b : ℝ}
    (hX : @Measurable Ω ℝ mΩ _ X) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b)
    (hmean : μ[X | m] =ᵐ[μ] 0) :
    HasCondSubgaussianMGF m hm X ((‖b - a‖₊ / 2) ^ 2) μ where
  integrable_exp_mul t := by
    rw [condExpKernel_comp_trim hm]
    exact integrable_exp_mul_of_mem_Icc hX.aemeasurable hb
  mgf_le := by
    have hInt : Integrable X μ := Integrable.of_mem_Icc a b hX.aemeasurable hb
    have hb_kernel : ∀ᵐ ω' ∂(μ.trim hm),
        ∀ᵐ ω ∂(condExpKernel μ m ω'), X ω ∈ Set.Icc a b := by
      apply Measure.ae_ae_of_ae_comp
      rwa [condExpKernel_comp_trim hm]
    have hmean_trim : μ[X | m] =ᵐ[μ.trim hm] 0 :=
      (StronglyMeasurable.ae_eq_trim_iff (μ := μ) (f := μ[X | m]) (g := 0) hm
        stronglyMeasurable_condExp stronglyMeasurable_zero).mpr hmean
    have hmean_kernel : ∀ᵐ ω' ∂(μ.trim hm),
        (∫ ω, X ω ∂(condExpKernel μ m ω')) = 0 := by
      filter_upwards [hmean_trim,
        condExp_ae_eq_trim_integral_condExpKernel hm hInt] with ω hzero heq
      rw [← heq]
      exact hzero
    filter_upwards [hb_kernel, hmean_kernel] with ω' hb' hmean'
    intro t
    let ν : @Measure Ω mΩ := condExpKernel μ m ω'
    have hprob : IsProbabilityMeasure ν := inferInstance
    exact (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (μ := ν) (a := a) (b := b) hX.aemeasurable hb' hmean').mgf_le t

end LargestTypicalDegrees.Concentration

namespace LargestTypicalDegrees.Concentration

/-- **Azuma--Hoeffding for a martingale with uniformly bounded increments.**
After `n` increments, the centered martingale has the Gaussian tail
`exp (-ε² / (2 L² n))`.  In particular, increments bounded by `2` give
`exp (-ε² / (8 n))`, the constant in the homogeneous Pemantle--Peres step. -/
theorem measureReal_martingale_sub_initial_le_exp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} (hM : Martingale M ℱ μ)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |M (i + 1) ω - M i ω| ≤ L)
    (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ M n ω - M 0 ω} ≤
      Real.exp (-ε ^ 2 / (2 * L ^ 2 * n)) := by
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun i => ℱ (i + 1)
      mono' := fun _i _j hij => ℱ.mono (Nat.add_le_add_right hij 1)
      le' := fun i => ℱ.le (i + 1) }
  let Y : ℕ → Ω → ℝ := fun i ω => M (i + 1) ω - M i ω
  let cY : ℕ → ℝ≥0 := fun _ => (Real.toNNReal L) ^ 2
  have hYadapted : StronglyAdapted 𝒢 Y := by
    intro i
    exact (hM.stronglyAdapted (i + 1)).sub
      ((hM.stronglyAdapted i).mono (ℱ.mono (Nat.le_succ i)))
  have hYmeas (i : ℕ) : Measurable (Y i) :=
    ((hYadapted i).mono (𝒢.le i)).measurable
  have hYmean (i : ℕ) : (∫ ω, Y i ω ∂μ) = 0 := by
    dsimp [Y]
    rw [integral_sub (hM.integrable (i + 1)) (hM.integrable i)]
    have hzero : (∫ ω, M (i + 1) ω ∂μ) = ∫ ω, M i ω ∂μ := by
      have h0 : μ[M (i + 1) | ℱ i] =ᵐ[μ] M i :=
        hM.condExp_ae_eq (Nat.le_succ i)
      calc
        (∫ ω, M (i + 1) ω ∂μ) = ∫ ω, (μ[M (i + 1) | ℱ i]) ω ∂μ :=
          (integral_condExp (ℱ.le i)).symm
        _ = ∫ ω, M i ω ∂μ := integral_congr_ae h0
    rw [hzero, sub_self]
  have hYbound (i : ℕ) : ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-L) L := by
    filter_upwards [hbound i] with ω hω
    exact abs_le.mp hω
  have hparam : (((‖L - -L‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = L ^ 2 := by
    have h : L - -L = 2 * L := by ring
    rw [h]
    simp [Real.nnnorm_of_nonneg, hL]
  have hparam_nn : ((‖L - -L‖₊ / 2) ^ 2) = (Real.toNNReal L) ^ 2 := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_pow, Real.coe_toNNReal L hL]
    exact hparam
  have hY0 : HasSubgaussianMGF (Y 0) (cY 0) μ := by
    rw [show cY 0 = ((‖L - -L‖₊ / 2) ^ 2) from hparam_nn.symm]
    exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hYmeas 0).aemeasurable (hYbound 0) (hYmean 0)
  have hcondMean (i : ℕ) : μ[Y (i + 1) | 𝒢 i] =ᵐ[μ] 0 := by
    have hsub := condExp_sub (hM.integrable (i + 2)) (hM.integrable (i + 1)) (ℱ (i + 1))
    have hnext := hM.condExp_ae_eq (μ := μ) (i := i + 1) (j := i + 2) (Nat.le_succ (i + 1))
    have hprev := hM.condExp_ae_eq (μ := μ) (i := i + 1) (j := i + 1) le_rfl
    filter_upwards [hsub, hnext, hprev] with ω hs hn hp
    change (μ[M (i + 2) - M (i + 1) | ℱ (i + 1)]) ω = 0
    rw [hs]
    simp only [Pi.sub_apply]
    rw [hn, hp, sub_self]
  have hsubG : ∀ i < n - 1,
      HasCondSubgaussianMGF (𝒢 i) (𝒢.le i) (Y (i + 1)) (cY (i + 1)) μ := by
    intro i _hi
    rw [show cY (i + 1) = ((‖L - -L‖₊ / 2) ^ 2) from hparam_nn.symm]
    exact hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero
      (𝒢.le i) (hYmeas (i + 1)) (hYbound (i + 1)) (hcondMean i)
  have htail := measure_sum_ge_le_of_hasCondSubgaussianMGF
    hYadapted hY0 n hsubG hε
  have hsum (ω : Ω) : (∑ i ∈ range n, Y i ω) = M n ω - M 0 ω := by
    exact Finset.sum_range_sub (fun i => M i ω) n
  have hcsum : (((∑ _i ∈ range n, cY 0 : ℝ≥0) : ℝ)) = L ^ 2 * n := by
    simp [cY, Real.coe_toNNReal L hL]
    ring
  rw [show {ω | ε ≤ ∑ i ∈ range n, Y i ω} = {ω | ε ≤ M n ω - M 0 ω} by
    ext ω
    simp only [Set.mem_ofPred_eq, hsum]] at htail
  convert htail using 1
  · congr 2
    simp only [cY, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [Real.coe_toNNReal L hL]
    ring

end LargestTypicalDegrees.Concentration

namespace LargestTypicalDegrees.Concentration

/-- Two-sided bounded-increment Azuma--Hoeffding inequality. -/
theorem measureReal_abs_martingale_sub_initial_le_exp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} (hM : Martingale M ℱ μ)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, |M (i + 1) ω - M i ω| ≤ L)
    (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |M n ω - M 0 ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * L ^ 2 * n)) := by
  let N : ℕ → Ω → ℝ := fun i ω => -M i ω
  have hN : Martingale N ℱ μ := by
    change Martingale (-M) ℱ μ
    exact hM.neg
  have hNbound : ∀ i, ∀ᵐ ω ∂μ, |N (i + 1) ω - N i ω| ≤ L := by
    intro i
    filter_upwards [hbound i] with ω hω
    have heq : N (i + 1) ω - N i ω = -(M (i + 1) ω - M i ω) := by
      dsimp [N]
      ring
    rw [heq, abs_neg]
    exact hω
  have hu := measureReal_martingale_sub_initial_le_exp hM hL hbound n hε
  have hl := measureReal_martingale_sub_initial_le_exp hN hL hNbound n hε
  have hset : {ω | ε ≤ |M n ω - M 0 ω|} =
      {ω | ε ≤ M n ω - M 0 ω} ∪ {ω | ε ≤ N n ω - N 0 ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    dsimp [N]
    rw [show -M n ω - -M 0 ω = -(M n ω - M 0 ω) by ring]
    rcases le_total 0 (M n ω - M 0 ω) with h | h
    · rw [abs_of_nonneg h]
      constructor
      · exact Or.inl
      · rintro (h' | h')
        · exact h'
        · linarith
    · rw [abs_of_nonpos h]
      constructor
      · exact Or.inr
      · rintro (h' | h')
        · linarith
        · exact h'
  rw [hset]
  calc
    μ.real ({ω | ε ≤ M n ω - M 0 ω} ∪ {ω | ε ≤ N n ω - N 0 ω}) ≤
        μ.real {ω | ε ≤ M n ω - M 0 ω} + μ.real {ω | ε ≤ N n ω - N 0 ω} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (2 * L ^ 2 * n)) +
        Real.exp (-ε ^ 2 / (2 * L ^ 2 * n)) := add_le_add hu hl
    _ = 2 * Real.exp (-ε ^ 2 / (2 * L ^ 2 * n)) := by ring

end LargestTypicalDegrees.Concentration
