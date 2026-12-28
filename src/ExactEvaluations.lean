import ArcsineProfileIntegral
import DmaxDoubleSeries
import ZetaTailBound

/-!
# Exact evaluations for "The largest and typical degrees"

This module collects the completed analytic evaluation track.  Nothing in it
asserts any of the paper's asymptotic main theorems; those require the separate
combinatorial, ergodic, and probabilistic developments.
-/

open scoped BigOperators Real Nat Complex
open Real

namespace LargestTypicalDegrees.ExactEvaluations

/-- The paper's original profile integral has the rapidly converging zeta
expansion proved in the remark after the maximal-degree theorem. -/
theorem sturmianProfileIntegral_eq_zeta {h : ℕ} (hh : 2 ≤ h) :
    sturmianProfileIntegral h =
      2 / 3 + 16 / π ^ 2 * ∑' j : ℕ, arcsineZetaTerm h j := by
  rw [sturmianProfileIntegral_eq_rounding, sturmianRoundingIntegral_eq_zeta hh]

end LargestTypicalDegrees.ExactEvaluations
