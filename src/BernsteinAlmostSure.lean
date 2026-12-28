/-
Almost-sure simultaneous concentration for a sequence of finite families of
independent unit-interval sums.  This is the Borel--Cantelli bridge from the
variance-sensitive estimates to the good interval events used in entropy
assembly; no independence between different indices `n` is required.
-/
import VarianceBernstein
import Concentration

open scoped BigOperators Topology ENNReal
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

/-- If the explicit Bernstein/union-bound probabilities are summable, then
almost surely every coordinate-subset sum in every sufficiently late finite
family is simultaneously within its prescribed error window.  The summands
may be coupled arbitrarily across the sequence index `n`. -/
theorem ae_eventually_forall_mem_abs_sum_sub_lt_of_summable_bernstein
    {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → ι → Ω → ℝ)
    (h_indep : ∀ n, iIndepFun (X n) μ)
    (hmeas : ∀ n i, Measurable (X n i))
    (hb : ∀ n i, ∀ᵐ ω ∂μ, X n i ω ∈ Set.Icc (0 : ℝ) 1)
    (A : ℕ → Finset κ) (I : ℕ → κ → Finset ι) (V ε : ℕ → ℝ)
    (hvar : ∀ n a, a ∈ A n → (∑ i ∈ I n a, variance (X n i) μ) ≤ V n)
    (hε : ∀ n, 0 ≤ ε n)
    (hsum : Summable fun n => ((A n).card : ℝ) *
      (2 * Real.exp (-(ε n) ^ 2 / (2 * (2 * V n + ε n))))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ a ∈ A n,
      |(∑ i ∈ I n a, X n i ω) - ∑ i ∈ I n a, ∫ ω, X n i ω ∂μ| < ε n := by
  let bad : ℕ → Set Ω := fun n => {ω | ∃ a ∈ A n, ε n ≤
    |(∑ i ∈ I n a, X n i ω) - ∑ i ∈ I n a, ∫ ω, X n i ω ∂μ|}
  have hbad_le (n : ℕ) : μ.real (bad n) ≤ ((A n).card : ℝ) *
      (2 * Real.exp (-(ε n) ^ 2 / (2 * (2 * V n + ε n)))) :=
    measureReal_exists_abs_sum_sub_le_exp_bernstein
      (X n) (h_indep n) (hmeas n) (hb n) (A n) (I n)
      (hvar n) (hε n)
  have hbad : Summable fun n => μ.real (bad n) :=
    Summable.of_nonneg_of_le (fun n => measureReal_nonneg) hbad_le hsum
  have htop := tsum_measure_ne_top_of_summable_real hbad
  filter_upwards [MeasureTheory.ae_eventually_notMem htop] with ω hω
  filter_upwards [hω] with n hn
  intro a ha
  apply lt_of_not_ge
  intro hle
  exact hn ⟨a, ha, hle⟩

end LargestTypicalDegrees.Concentration
