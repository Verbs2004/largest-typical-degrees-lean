/-
Exact telescoping of the weighted Bessel-square series.

Mathlib does not currently provide Bessel functions, so this module isolates the
pure recurrence argument.  It applies to any sequence satisfying the classical
three-term recurrence; no analytic property is used until the final limit.
-/
import Mathlib

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- The classical three-term recurrence for Bessel functions of the first kind,
written at successor order `k + 1`. -/
def BesselThreeTermRecurrence (a : ℝ) (J : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 2 * (k + 1 : ℝ) * J (k + 1) = a * (J k + J (k + 2))

/-- The telescoping term used to evaluate `∑ k * J_k(a)^2`. -/
noncomputable def besselT (a : ℝ) (J : ℕ → ℝ) (k : ℕ) : ℝ :=
  a ^ 2 / 2 * (J k ^ 2 + J (k + 1) ^ 2) -
    a / 2 * (2 * (k : ℝ) + 1) * J k * J (k + 1)

/-- One exact recurrence step.  The defect is a polynomial multiple of the
three-term recurrence, so no division by `a` is needed. -/
theorem besselT_sub_of_recurrence {a : ℝ} {J : ℕ → ℝ}
    (hJ : BesselThreeTermRecurrence a J) (k : ℕ) :
    besselT a J k - besselT a J (k + 1) = (k + 1 : ℝ) * J (k + 1) ^ 2 := by
  have hrec : a * J k + a * J (k + 2) - 2 * (k + 1 : ℝ) * J (k + 1) = 0 := by
    have h := hJ k
    linarith
  unfold besselT
  push_cast
  linear_combination ((a * J k - a * J (k + 2) + J (k + 1)) / 2) * hrec

/-- Finite weighted Bessel-square sums telescope exactly. -/
theorem bessel_weighted_sq_sum_range {a : ℝ} {J : ℕ → ℝ}
    (hJ : BesselThreeTermRecurrence a J) (n : ℕ) :
    (∑ k ∈ range n, (k + 1 : ℝ) * J (k + 1) ^ 2) =
      besselT a J 0 - besselT a J n := by
  rw [← sum_range_sub' (besselT a J) n]
  apply sum_congr rfl
  intro k _
  exact (besselT_sub_of_recurrence hJ k).symm

/-- The exact weighted Bessel-square evaluation, assuming only the recurrence
and decay of the telescoping term. -/
theorem hasSum_bessel_weighted_sq {a : ℝ} {J : ℕ → ℝ}
    (hJ : BesselThreeTermRecurrence a J)
    (hT : Tendsto (besselT a J) atTop (𝓝 0)) :
    HasSum (fun k : ℕ => (k + 1 : ℝ) * J (k + 1) ^ 2)
      (a ^ 2 / 2 * (J 0 ^ 2 + J 1 ^ 2) - a / 2 * J 0 * J 1) := by
  have hnonneg (k : ℕ) : 0 ≤ (k + 1 : ℝ) * J (k + 1) ^ 2 := by positivity
  apply (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).2
  have hlim : Tendsto (fun n => besselT a J 0 - besselT a J n) atTop
      (𝓝 (besselT a J 0 - 0)) := tendsto_const_nhds.sub hT
  simp only [sub_zero] at hlim
  have heq : besselT a J 0 =
      a ^ 2 / 2 * (J 0 ^ 2 + J 1 ^ 2) - a / 2 * J 0 * J 1 := by
    simp [besselT]
  rw [← heq]
  apply hlim.congr'
  filter_upwards [Filter.Eventually.of_forall (fun n => bessel_weighted_sq_sum_range hJ n)]
  intro n hn
  exact hn.symm

/-- Summability of the weighted square series under the same elementary
hypotheses. -/
theorem summable_bessel_weighted_sq {a : ℝ} {J : ℕ → ℝ}
    (hJ : BesselThreeTermRecurrence a J)
    (hT : Tendsto (besselT a J) atTop (𝓝 0)) :
    Summable (fun k : ℕ => (k + 1 : ℝ) * J (k + 1) ^ 2) :=
  ⟨_, hasSum_bessel_weighted_sq hJ hT⟩

/-- `tsum` form of the paper's identity (5.7). -/
theorem tsum_bessel_weighted_sq {a : ℝ} {J : ℕ → ℝ}
    (hJ : BesselThreeTermRecurrence a J)
    (hT : Tendsto (besselT a J) atTop (𝓝 0)) :
    (∑' k : ℕ, (k + 1 : ℝ) * J (k + 1) ^ 2) =
      a ^ 2 / 2 * (J 0 ^ 2 + J 1 ^ 2) - a / 2 * J 0 * J 1 :=
  (hasSum_bessel_weighted_sq hJ hT).tsum_eq

end LargestTypicalDegrees
