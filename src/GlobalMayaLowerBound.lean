import GlobalMayaHeight

/-!
# Actual near-maximizer lower bound with the height input discharged

This is the deterministic quadratic lower bound for every Young diagram whose
side lengths and arcsine reference fit in the chosen support box.  There is no
separate cumulative-energy hypothesis: it is supplied by `GlobalMayaHeight`.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- **Actual truncated quadratic lower bound, with all Maya support, window,
and cumulative-height inputs discharged.**  The remaining expression contains
the actual total quadratic energy, the nonnegative integer residual, and the
explicit `sqrt(J * (t + Q)) * log N` pairing error. -/
theorem actual_arcsine_truncated_intervalEnergy_lower_bound_discharged
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram) {J N : ℕ}
    (hJ : 1 ≤ J) (hN1 : 1 ≤ N) (hJN : J ≤ N)
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card) :
    t * sturmianWeightedProfileEnergy +
        (∑ h ∈ Finset.Icc 2 J, hookCoeff h *
          (∑' a : ℤ, roundingResidual (integerWindowCount (eta μ) a h)
            (arcsineWindowMean t h a))) -
      (4 * ((J : ℝ) + 1) + t / (J : ℝ)) -
      ((2 / Real.pi) * √(384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) *
        √(2 * (8 * t / Real.pi ^ 2 + 1 +
            totalIntervalEnergy μ.card (mayaPerturbation μ (smoothedArcsine t))) +
          4 * (1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))) / Real.pi ^ 2)) ≤
      ∑ h ∈ Finset.Icc 2 J, hookCoeff h *
        intervalEnergy μ.card h (mayaPerturbation μ (smoothedArcsine t)) := by
  let x := mayaPerturbation μ (smoothedArcsine t)
  obtain ⟨hx, _⟩ := mayaPerturbation_supportBox_arcsine ht μ hrow hcol hN hNc
  have hE := hHalfEnergy_cumulativeDiscrepancy_arcsine_le_main
    ht μ hrow hcol hN hNc
  rw [totalIntervalEnergy_eq_of_le hNc hx] at hE
  exact actual_arcsine_truncated_intervalEnergy_lower_bound
    ht μ hJ hN1 hJN hrow hcol hN hNc hE

/-- Dropping the nonnegative integer residual gives the global maximal-degree
lower envelope in its simplest form. -/
theorem actual_arcsine_truncated_intervalEnergy_lower_envelope
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram) {J N : ℕ}
    (hJ : 1 ≤ J) (hN1 : 1 ≤ N) (hJN : J ≤ N)
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card) :
    t * sturmianWeightedProfileEnergy -
      (4 * ((J : ℝ) + 1) + t / (J : ℝ)) -
      ((2 / Real.pi) * √(384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) *
        √(2 * (8 * t / Real.pi ^ 2 + 1 +
            totalIntervalEnergy μ.card (mayaPerturbation μ (smoothedArcsine t))) +
          4 * (1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))) / Real.pi ^ 2)) ≤
      ∑ h ∈ Finset.Icc 2 J, hookCoeff h *
        intervalEnergy μ.card h (mayaPerturbation μ (smoothedArcsine t)) := by
  have H := actual_arcsine_truncated_intervalEnergy_lower_bound_discharged
    ht μ hJ hN1 hJN hrow hcol hN hNc
  have hres : 0 ≤ ∑ h ∈ Finset.Icc 2 J, hookCoeff h *
      (∑' a : ℤ, roundingResidual (integerWindowCount (eta μ) a h)
        (arcsineWindowMean t h a)) := by
    apply Finset.sum_nonneg
    intro h _
    exact mul_nonneg (hookCoeff_nonneg_all h)
      (tsum_nonneg fun a => roundingResidual_nonneg _ _)
  linarith

end LargestTypicalDegrees
