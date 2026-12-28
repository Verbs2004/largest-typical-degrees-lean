/-
Cubic de-Poissonization for exponential squared-logarithm tails.

This connects the proved analytic majorants to the accepted Phase-3
Poisson-mixture interface.  The probability bound remains an explicit input:
this file does not assert the BOO law, strong-Rayleigh stability, or the Bessel
estimates needed to establish it for the paper's actual Maya process.
-/
import EntropyTailDecay
import PoissonizedEntropy

open scoped BigOperators Topology NNReal Nat ENNReal
open Finset Filter MeasureTheory Real ProbabilityTheory

namespace LargestTypicalDegrees.Poissonized

/-- Conditional tails are summable when the Poissonized bound has the paper's
`exp (-c log²)` concentration term and a polynomial error of degree at least
three. -/
theorem summable_conditional_of_exp_neg_log_sq_add_inv_pow_bound
    {P : Type*} [MeasurableSpace P] (μ : ℕ → Measure P)
    [∀ n, IsProbabilityMeasure (μ n)] (N : P → ℕ)
    (hN : ∀ n, ∀ᵐ y ∂μ n, N y = n)
    (bad : ℕ → Set P) (hbad : ∀ n, MeasurableSet (bad n))
    {c A D : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (q : ℕ) (hq : 3 ≤ q)
    (hbound : ∀ n : ℕ, (poissonMixture (n + 1 : ℝ≥0) μ).real (bad (n + 1)) ≤
      A * Real.exp (-c * (Real.log ((n : ℝ) + 2)) ^ 2) +
        D / (((n + 2 : ℕ) : ℝ) ^ q)) :
    Summable fun n => (μ (n + 1)).real (bad (n + 1)) := by
  obtain ⟨C, hC, hCbound⟩ :=
    Concentration.exists_cubic_bound_exp_neg_log_sq_add_inv_pow hc hA hD q hq
  exact summable_conditional_of_cubic_poissonMixture_bound μ N hN bad hbad hC
    (fun n => (hbound n).trans (hCbound n))

/-- Almost-sure entropy convergence from the same explicit Poissonized tail
shape.  All remaining model-specific work is contained in `hbound`. -/
theorem ae_tendsto_entropy_of_exp_neg_log_sq_add_inv_pow_bound
    {P : Type*} [MeasurableSpace P] (μ : ℕ → Measure P)
    [∀ n, IsProbabilityMeasure (μ n)] (N : P → ℕ)
    (hN : ∀ n, ∀ᵐ y ∂μ n, N y = n)
    (info : ℕ → P → ℝ) (H : ℝ)
    {c A D : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (q : ℕ) (hq : 3 ≤ q)
    (bad : ℕ → Set P) (hbad : ∀ n, MeasurableSet (bad n))
    (hbad_def : ∀ n, bad n = {y | plancherelEntropyWindow n <
      |info n y - H * Real.sqrt (n : ℝ)|})
    (hbound : ∀ n : ℕ, (poissonMixture (n + 1 : ℝ≥0) μ).real (bad (n + 1)) ≤
      A * Real.exp (-c * (Real.log ((n : ℝ) + 2)) ^ 2) +
        D / (((n + 2 : ℕ) : ℝ) ^ q))
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (X : ℕ → Ω → P) (hX : ∀ n, MeasurePreserving (X n) ν (μ n)) :
    ∀ᵐ ω ∂ν, Tendsto (fun n => info n (X n ω) / Real.sqrt (n : ℝ)) atTop (𝓝 H) := by
  obtain ⟨C, hC, hCbound⟩ :=
    Concentration.exists_cubic_bound_exp_neg_log_sq_add_inv_pow hc hA hD q hq
  exact ae_tendsto_entropy_of_cubic_poissonized_tail μ N hN info H C hC
    bad hbad hbad_def (fun n => (hbound n).trans (hCbound n)) X hX

end LargestTypicalDegrees.Poissonized
