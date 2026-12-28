/-
Nondegeneracy and a cardinal upper bound for actual finite Bessel-window counts.

The diagonal identity at site `-1` is uniform in the real Bessel argument.
It follows from the already proved vacuum-defect reflection and the shift of
the positive Bessel tail; no large-order existence statement is needed.
-/
import BesselWindowRankCNA
import BesselFinitePerturbation
import BesselTotalCount

noncomputable section

open scoped BigOperators Matrix ENNReal NNReal Nat Classical
open Finset MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.PlancherelMaya
open LargestTypicalDegrees.Concentration.Phase6

/-- The tail at site `-1` is the zero-order square plus the tail at site `0`. -/
theorem besselProjectionX_negOne_eq_zero_sq_add (x : ℝ) :
    besselProjectionX (-1) (-1) x = (besselJ 0 x) ^ 2 +
      besselProjectionX 0 0 x := by
  simp only [besselProjectionX]
  rw [(summable_besselTail_mul (-1) (-1) x).tsum_eq_zero_add]
  congr 1
  · norm_num [besselTail, besselJZ, pow_two]
  · apply tsum_congr
    intro a
    simp only [besselTail]
    congr 2 <;> push_cast <;> ring

/-- A uniform positive lower bound for the diagonal Bessel projection at `-1`. -/
theorem one_half_le_besselProjectionX_negOne (x : ℝ) :
    (1 / 2 : ℝ) ≤ besselProjectionX (-1) (-1) x := by
  have hreflect := one_sub_besselProjectionX_negSucc 0 x
  norm_num at hreflect
  change 1 - besselProjectionX (-1) (-1) x = besselProjectionX 0 0 x at hreflect
  rw [besselProjectionX_negOne_eq_zero_sq_add] at hreflect ⊢
  nlinarith [sq_nonneg (besselJ 0 x)]

/-- The total-count mean is bounded by the number of sites in the window. -/
theorem totalCountMean_besselWindow_le_card (I : Finset ℤ) (x : ℝ) :
    totalCountMean (besselWindowPMF I x) ≤ (I.card : ℝ) := by
  rw [totalCountMean_besselWindow_eq_trace]
  calc
    (besselWindowKernel I x).trace ≤ ∑ _i : I, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _hi
      change besselProjectionX i.1 i.1 x ≤ 1
      have heq : besselProjectionX i.1 i.1 x = besselProjection i.1 i.1 (x / 2) := by
        rw [← besselProjectionX_eq]
        congr 1 <;> ring
      rw [heq]
      exact (besselProjection_diag_mem_Icc i.1 (x / 2)).2
    _ = (I.card : ℝ) := by simp

/-- Every window containing `-1` has a uniformly nondegenerate count mean. -/
theorem one_half_le_totalCountMean_besselWindow (I : Finset ℤ) (x : ℝ)
    (hI : (-1 : ℤ) ∈ I) :
    (1 / 2 : ℝ) ≤ totalCountMean (besselWindowPMF I x) := by
  rw [totalCountMean_besselWindow_eq_trace]
  let i : I := ⟨-1, hI⟩
  have hle := Finset.single_le_sum
    (s := Finset.univ) (f := fun j : I => besselWindowKernel I x j j)
    (fun j _hj => (besselWindowKernel_posSemidef I x).diag_nonneg)
    (Finset.mem_univ i)
  have hdiag : (1 / 2 : ℝ) ≤ besselWindowKernel I x i i := by
    exact one_half_le_besselProjectionX_negOne x
  exact hdiag.trans hle

/-- Positivity form used by the actual Bessel-window CNA theorem. -/
theorem totalCountMean_besselWindow_pos (I : Finset ℤ) (x : ℝ)
    (hI : (-1 : ℤ) ∈ I) :
    0 < totalCountMean (besselWindowPMF I x) := by
  exact lt_of_lt_of_le (by norm_num) (one_half_le_totalCountMean_besselWindow I x hI)

end LargestTypicalDegrees.Concentration
