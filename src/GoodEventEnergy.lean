/-
Deterministic energy estimates on a finite-window good event.

The event is formulated directly with intervals intersected with the support
box.  Thus it is the event used by the truncated quadratic energy, not a
count-PMF or covering condition.  No determinantal-law identification is used.
-/
import ArcsineEnergyTail
import ClippedEnergy

noncomputable section

open scoped BigOperators Topology NNReal ENNReal
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.Concentration.GeneralClippedEnergy

/-- Every interval, after intersection with `supportBox N`, has discrepancy at
most `R`.  This is the deterministic content of the paper's all-interval good
event for a configuration supported in that box. -/
def WindowGood (N : ℕ) (R : ℝ) (x : ℤ → ℝ) : Prop :=
  ∀ a (h : ℕ), |∑ i ∈ supportBox N,
    if i ∈ Finset.Ico a (a + (h : ℤ)) then x i else 0| ≤ R

/-- The unrestricted form of the all-interval bound. -/
def AllIntervalGood (R : ℝ) (x : ℤ → ℝ) : Prop :=
  ∀ a (h : ℕ), |intervalSum x a h| ≤ R

lemma windowGood_nonneg {N : ℕ} {R : ℝ} {x : ℤ → ℝ}
    (hgood : WindowGood N R x) : 0 ≤ R := by
  have h := hgood 0 0
  simpa using h

lemma allIntervalGood_nonneg {R : ℝ} {x : ℤ → ℝ}
    (hgood : AllIntervalGood R x) : 0 ≤ R := by
  have h := hgood 0 0
  simpa [AllIntervalGood, intervalSum] using h

/-- On a configuration supported in the box, the finite-window and unrestricted
all-interval formulations coincide. -/
theorem allIntervalGood_of_windowGood {N : ℕ} {R : ℝ} {x : ℤ → ℝ}
    (hx : ∀ i ∉ supportBox N, x i = 0) (hgood : WindowGood N R x) :
    AllIntervalGood R x := by
  intro a h
  rw [intervalSum_eq_box hx]
  exact hgood a h

theorem windowGood_of_allIntervalGood {N : ℕ} {R : ℝ} {x : ℤ → ℝ}
    (hx : ∀ i ∉ supportBox N, x i = 0) (hgood : AllIntervalGood R x) :
    WindowGood N R x := by
  intro a h
  rw [← intervalSum_eq_box hx]
  exact hgood a h

/-- Zero charge and the all-interval bound give the same bound for every
centered cumulative discrepancy, including both exterior arms. -/
theorem abs_cumulativeDiscrepancy_le_of_allIntervalGood
    {N : ℕ} {R : ℝ} {x : ℤ → ℝ}
    (hx : ∀ i ∉ supportBox N, x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0)
    (hgood : AllIntervalGood R x) (j : ℤ) :
    |cumulativeDiscrepancy x N j| ≤ R := by
  by_cases hj : -(N : ℤ) - 1 ≤ j
  · let h : ℕ := (j - (-(N : ℤ) - 1)).toNat
    have hh : -(N : ℤ) - 1 + (h : ℤ) = j := by
      dsimp [h]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have H := hgood (-(N : ℤ) - 1) h
    rw [intervalSum_eq_realPartialSums_diff, hh] at H
    simpa only [cumulativeDiscrepancy] using H
  · have hjbox : j ∉ supportBox N := by
      simp only [supportBox, Finset.mem_Icc, not_and_or, not_le]
      left
      omega
    rw [cumulativeDiscrepancy_eq_zero_of_notMem_supportBox hx hsum hjbox,
      abs_zero]
    exact allIntervalGood_nonneg hgood

/-- Clipping does nothing to a number already in its clipping range. -/
lemma clip_eq_self_of_abs_le {R x : ℝ} (hx : |x| ≤ R) :
    clip R x = x := by
  rw [abs_le] at hx
  unfold clip
  rw [min_eq_right hx.2, max_eq_right]
  exact hx.1

/-- On the all-interval good event the clipped finite energy is exactly the
original truncated interval energy. -/
theorem clippedWindowEnergy_eq_truncatedIntervalEnergy_of_good
    {N : ℕ} {R : ℝ} {x : ℤ → ℝ}
    (lags : Finset ℕ) (hgood : AllIntervalGood R x) :
    clippedWindowEnergy R hookCoeff lags (startBox N) x =
      ∑ h ∈ lags, hookCoeff h * intervalEnergy N h x := by
  classical
  unfold clippedWindowEnergy intervalEnergy
  apply Finset.sum_congr rfl
  intro h _hh
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _ha
  change hookCoeff h * clip R (intervalSum x a h) ^ 2 = _
  rw [clip_eq_self_of_abs_le (hgood a h)]

/-- The part of total interval energy above the lag cutoff is nonnegative and
has the explicit good-event bound supplied by the support-tail estimate. -/
theorem abs_totalIntervalEnergy_sub_truncated_le_of_good
    {N J : ℕ} {R : ℝ} {x : ℤ → ℝ}
    (hx : ∀ i ∉ supportBox N, x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0)
    (hJ : 1 ≤ J) (hgood : AllIntervalGood R x) :
    |totalIntervalEnergy N x -
      ∑ h ∈ Finset.Icc 2 J, hookCoeff h * intervalEnergy N h x| ≤
      (2 * ((2 * N + 1 : ℕ) : ℝ) * R ^ 2) / (J : ℝ) := by
  have hR : 0 ≤ R := allIntervalGood_nonneg hgood
  have hsplit := totalIntervalEnergy_eq_truncated_add_tail hx hsum J
  have htail := intervalEnergy_tail_le hx hsum hJ hR (fun h a => hgood a h)
  have hnonneg : 0 ≤ ∑' h : ℕ,
      if J < h then hookCoeff h * intervalEnergy N h x else 0 := by
    apply tsum_nonneg
    intro h
    split_ifs
    · exact mul_nonneg (hookCoeff_nonneg_all h) (intervalEnergy_nonneg _ _ _)
    · exact le_rfl
  rw [hsplit]
  have heq : (∑ h ∈ Finset.Icc 2 J, hookCoeff h * intervalEnergy N h x) +
      (∑' h : ℕ, if J < h then hookCoeff h * intervalEnergy N h x else 0) -
      (∑ h ∈ Finset.Icc 2 J, hookCoeff h * intervalEnergy N h x) =
      ∑' h : ℕ, if J < h then hookCoeff h * intervalEnergy N h x else 0 := by
    ring
  rw [heq, abs_of_nonneg hnonneg]
  exact htail

/-- The finite-window good event controls the actual arcsine linear
coefficient, after passing through the cumulative-discrepancy bound. -/
theorem abs_supportBox_arcsineLinearCoefficient_mul_le_of_good
    {t : ℝ} (ht : 0 < t) {N : ℕ} (J : ℕ) {R : ℝ} {x : ℤ → ℝ}
    (hx : ∀ i ∉ supportBox N, x i = 0)
    (hsum : ∑ i ∈ supportBox N, x i = 0)
    (hgood : AllIntervalGood R x) :
    |∑ i ∈ supportBox N, arcsineLinearCoefficient t J i * x i| ≤
      8 * R * (J : ℝ) := by
  have hR : 0 ≤ R := allIntervalGood_nonneg hgood
  exact abs_supportBox_arcsineLinearCoefficient_mul_le_eight
    ht J N x hx hsum R hR
      (abs_cumulativeDiscrepancy_le_of_allIntervalGood hx hsum hgood)

end LargestTypicalDegrees.Concentration
