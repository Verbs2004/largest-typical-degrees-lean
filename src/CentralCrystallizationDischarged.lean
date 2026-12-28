import CentralExteriorCounts

/-!
# Central crystallization with count-estimate inputs discharged

The position marginal is proved by the lattice Riemann estimate.  The
residual-to-two-value comparison and both exterior-defect comparisons are also
proved.  The remaining fixed-lag residual-energy and cumulative-discrepancy
estimates are deliberately explicit inputs.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise Real Nat BoundedContinuousFunction

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

/-- Central Maya hook-count limit from the actual fixed-lag residual energies
and cumulative-discrepancy estimates.  Unlike the earlier capstone, this
theorem does not assume weak convergence of the position marginal or any of
the three bad-fraction limits. -/
theorem tendsto_centralMayaHookStarts_of_residualEnergy_discrepancy
    {C : ℝ} [Fact (0 < C)] (μ : ℕ → YoungDiagram)
    (R : ℕ → ℕ) (t : ℕ → ℝ)
    (hR : ∀ n, 0 < R n) (hRtop : Tendsto R atTop atTop)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0))
    (hsupport : ∀ n a, a ∈ Finset.Icc (-(R n : ℤ)) (R n : ℤ) →
      |(a : ℝ) / t n| ≤ C)
    (hRt : Tendsto (fun n => (R n : ℝ) / t n) atTop (𝓝 C))
    (S : ℕ → ℕ) (hSt : Tendsto (fun n => (S n : ℝ) / t n) atTop (𝓝 2))
    (henergy : ∀ (r : ℤ) (h : ℕ), 0 < h →
      Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) *
        centralResidualEnergy (R n) r h (eta (μ n)) (smoothedArcsine (t n)))
        atTop (𝓝 0))
    (B : ℕ → ℝ)
    (hRcard : ∀ᶠ n in atTop, S n ≤ (μ n).card)
    (hleft : ∀ᶠ n in atTop,
      |mayaCumulativeDiscrepancy (μ n) (-(S n : ℤ))| ≤ B n)
    (hright : ∀ᶠ n in atTop,
      |mayaCumulativeDiscrepancy (μ n) (S n : ℤ)| ≤ B n)
    (hB0 : Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * B n) atTop (𝓝 0))
    (k : ℕ) :
    Tendsto (fun n => ((centralMayaHookStarts (μ n) (R n) k).card : ℝ) /
      (2 * (R n : ℝ))) atTop (𝓝 (centralHookLimit C k)) := by
  have hpos := tendsto_positionLaw_centralEmpiricalLaw (fun n => eta (μ n))
    R t hR ht ht0 hRt
  apply tendsto_centralMayaHookStarts_of_counts μ R t hR hRtop ht ht0
    hsupport hpos
  · intro r h hh κ δ hκ hδ
    have hκ' : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
    have hδ' : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
    exact tendsto_centralBadWindowFraction_arcsine_of_residual R hR t ht ht0
      (fun n => eta (μ n)) r h (κ : ℝ) (δ : ℝ) hκ' hδ' (henergy r h hh)
  · intro r κ hκ
    have hκ' : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
    exact tendsto_centralRightBadFraction_of_discrepancy μ R S t ht ht0 hSt B r
      (κ : ℝ) hκ' hRcard hright hB0
  · intro r κ hκ
    have hκ' : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
    exact tendsto_centralLeftBadFraction_of_discrepancy μ R S t ht ht0 hSt B r
      (κ : ℝ) hκ' hleft hB0

/-- Standard start-box form of the residual-energy interface.  The inclusion
hypothesis says precisely that the shifted central sample belongs to the box
on which the paper's global residual sum is evaluated. -/
theorem tendsto_centralMayaHookStarts_of_windowEnergy_discrepancy
    {C : ℝ} [Fact (0 < C)] (μ : ℕ → YoungDiagram)
    (R : ℕ → ℕ) (t : ℕ → ℝ)
    (hR : ∀ n, 0 < R n) (hRtop : Tendsto R atTop atTop)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0))
    (hsupport : ∀ n a, a ∈ Finset.Icc (-(R n : ℤ)) (R n : ℤ) →
      |(a : ℝ) / t n| ≤ C)
    (hRt : Tendsto (fun n => (R n : ℝ) / t n) atTop (𝓝 C))
    (S : ℕ → ℕ) (hSt : Tendsto (fun n => (S n : ℝ) / t n) atTop (𝓝 2))
    (hsub : ∀ (r : ℤ) (h : ℕ), 0 < h → ∀ᶠ n in atTop,
      ∀ a ∈ centralSample (R n), a + r ∈ startBox (μ n).card h)
    (henergy : ∀ (h : ℕ), 0 < h →
      Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) *
        residualWindowEnergy (μ n).card h (eta (μ n)) (smoothedArcsine (t n)))
        atTop (𝓝 0))
    (B : ℕ → ℝ)
    (hRcard : ∀ᶠ n in atTop, S n ≤ (μ n).card)
    (hleft : ∀ᶠ n in atTop,
      |mayaCumulativeDiscrepancy (μ n) (-(S n : ℤ))| ≤ B n)
    (hright : ∀ᶠ n in atTop,
      |mayaCumulativeDiscrepancy (μ n) (S n : ℤ)| ≤ B n)
    (hB0 : Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * B n) atTop (𝓝 0))
    (k : ℕ) :
    Tendsto (fun n => ((centralMayaHookStarts (μ n) (R n) k).card : ℝ) /
      (2 * (R n : ℝ))) atTop (𝓝 (centralHookLimit C k)) := by
  apply tendsto_centralMayaHookStarts_of_residualEnergy_discrepancy μ R t
    hR hRtop ht ht0 hsupport hRt S hSt _ B hRcard hleft hright hB0 k
  intro r h hh
  exact tendsto_centralResidualFraction_of_windowEnergy R (fun n => (μ n).card)
    r h (fun n => eta (μ n)) (fun n => smoothedArcsine (t n)) (hsub r h hh)
    (henergy h hh)

end LargestTypicalDegrees
