/-
The full entrywise BOO resolvent identity on the bilateral integer lattice.
-/
import BooMixedResolvent

noncomputable section

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory Finset

namespace LargestTypicalDegrees

/-- **BOO's resolvent identity at every pair of integer sites and every real
parameter.**  The sum is the genuine bilateral `K * L` series. -/
theorem booCorrelation_add_mul_booL_sub_booL (t : ℝ) (i j : ℤ) :
    booCorrelationSite t i j +
        (∑' k : ℤ, booCorrelationSite t i k * booLSite t k j) - booLSite t i j = 0 := by
  cases i with
  | ofNat a =>
      cases j with
      | ofNat b =>
          by_cases hab : a = b
          · subst b
            exact booCorrelation_add_mul_booL_sub_booL_ofNat_diag a t
          · by_cases ht : t = 0
            · subst t
              exact booCorrelation_add_mul_booL_sub_booL_zero (a : ℤ) (b : ℤ)
            · exact booCorrelation_add_mul_booL_sub_booL_ofNat_ofNat_of_ne hab t ht
      | negSucc b =>
          exact booCorrelation_add_mul_booL_sub_booL_ofNat_negSucc a b t
  | negSucc a =>
      cases j with
      | ofNat b =>
          exact booCorrelation_add_mul_booL_sub_booL_negSucc_ofNat a b t
      | negSucc b =>
          by_cases hab : a = b
          · subst b
            exact booCorrelation_add_mul_booL_sub_booL_negSucc_diag a t
          · by_cases ht : t = 0
            · subst t
              exact booCorrelation_add_mul_booL_sub_booL_zero (Int.negSucc a) (Int.negSucc b)
            · exact booCorrelation_add_mul_booL_sub_booL_negSucc_negSucc_of_ne hab t ht

end LargestTypicalDegrees
