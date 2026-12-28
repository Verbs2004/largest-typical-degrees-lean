import RSKUnconditional
import ArcsineNearMaximizerAlgebra
import ArcsineRoundedPartition
import IntervalEnergyInvariance

/-!
# Linear support boxes for actual Maya configurations

Side-length bounds and support-box invariance discharge the finite-support,
zero-charge, and integer-window hypotheses of the near-maximizer energy algebra.
No near-maximizer or energy hypothesis is introduced in this module.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- A finite sum on a support box is unchanged by enlarging the box when the
summand vanishes outside the smaller box. -/
theorem sum_supportBox_eq_of_le {N M : ℕ} (hNM : N ≤ M) (f : ℤ → ℝ)
    (hf : ∀ i ∉ supportBox N, f i = 0) :
    (∑ i ∈ supportBox N, f i) = ∑ i ∈ supportBox M, f i := by
  apply Finset.sum_subset
  · intro i hi
    simp only [supportBox, mem_Icc] at hi ⊢
    have hNM' : (N : ℤ) ≤ (M : ℤ) := by exact_mod_cast hNM
    omega
  · intro i hiM hiN
    exact hf i hiN

/-- If both side lengths are at most `N`, the actual Maya perturbation from any
vacuum reference supported in the same box vanishes outside `supportBox N`. -/
theorem mayaPerturbation_eq_zero_of_notMem_supportBox_of_sideLengths
    {μ : YoungDiagram} {N : ℕ} {rho : ℤ → ℝ}
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hrho : ∀ i, i ∉ supportBox N → rho i = vacuumProfile i)
    {i : ℤ} (hi : i ∉ supportBox N) :
    mayaPerturbation μ rho i = 0 := by
  have heta : eta μ i = vacuum i := by
    simp only [supportBox, mem_Icc, not_and_or, not_le] at hi
    rcases hi with hi | hi
    · apply eta_eq_vacuum_of_lt_neg_height
      omega
    · apply eta_eq_vacuum_of_rowLen_zero_le
      omega
  unfold mayaPerturbation
  rw [heta, hrho i hi, vacuum_cast_eq_vacuumProfile]
  ring

/-- The actual integer window count differs from the arcsine window mean by
exactly the interval sum of the actual Maya perturbation. -/
theorem integerWindowCount_sub_arcsineWindowMean
    (μ : YoungDiagram) (t : ℝ) (a : ℤ) (h : ℕ) :
    ((integerWindowCount (eta μ) a h : ℝ) - arcsineWindowMean t h a) =
      intervalSum (mayaPerturbation μ (smoothedArcsine t)) a h := by
  rw [← arcsineWindowMean_eq_referenceWindowMean]
  exact (intervalSum_integer_sub_reference (eta μ) (smoothedArcsine t) a h).symm

/-- Support and zero charge for an actual arcsine/Maya perturbation on a linear
support box containing both the diagram and the arcsine reference. -/
theorem mayaPerturbation_supportBox_arcsine
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram) {N : ℕ}
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card) :
    (∀ i ∉ supportBox N, mayaPerturbation μ (smoothedArcsine t) i = 0) ∧
      (∑ i ∈ supportBox N, mayaPerturbation μ (smoothedArcsine t) i = 0) := by
  let x := mayaPerturbation μ (smoothedArcsine t)
  have hrho : ∀ i, i ∉ supportBox N → smoothedArcsine t i = vacuumProfile i := by
    intro i hi
    exact smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox ht hN hi
  have hx : ∀ i ∉ supportBox N, x i = 0 := by
    intro i hi
    exact mayaPerturbation_eq_zero_of_notMem_supportBox_of_sideLengths
      hrow hcol hrho hi
  have hcharge := sum_mayaPerturbation_arcsine ht μ (hN.trans hNc)
  rw [cellBox_eq_supportBox] at hcharge
  change (∑ i ∈ supportBox μ.card, x i) = 0 at hcharge
  rw [← sum_supportBox_eq_of_le hNc x hx] at hcharge
  exact ⟨hx, hcharge⟩

/-- **Actual near-maximizer quadratic lower bound on the cardinality box.**
The side-length and support assumptions are explicit geometric bounds only;
all Maya/window bookkeeping is discharged.  The supplied `E` is precisely the
cumulative-discrepancy energy majorant used by the global height estimate. -/
theorem actual_arcsine_truncated_intervalEnergy_lower_bound
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram) {J N : ℕ}
    (hJ : 1 ≤ J) (hN1 : 1 ≤ N) (hJN : J ≤ N)
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card)
    {E : ℝ}
    (hE : hHalfEnergy (cumulativeDiscrepancy
      (mayaPerturbation μ (smoothedArcsine t)) N) ≤ E) :
    t * sturmianWeightedProfileEnergy +
        (∑ h ∈ Finset.Icc 2 J, hookCoeff h *
          (∑' a : ℤ, roundingResidual (integerWindowCount (eta μ) a h)
            (arcsineWindowMean t h a))) -
      (4 * ((J : ℝ) + 1) + t / (J : ℝ)) -
      ((2 / Real.pi) * √(384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) * √E) ≤
      ∑ h ∈ Finset.Icc 2 J, hookCoeff h *
        intervalEnergy μ.card h (mayaPerturbation μ (smoothedArcsine t)) := by
  let x := mayaPerturbation μ (smoothedArcsine t)
  obtain ⟨hx, hsum⟩ := mayaPerturbation_supportBox_arcsine ht μ hrow hcol hN hNc
  have H := arcsine_truncated_intervalEnergy_lower_bound ht hJ hN1 hJN x hx hsum
    (fun h a => integerWindowCount (eta μ) a h)
    (fun h a => integerWindowCount_sub_arcsineWindowMean μ t a h) hE
  have hident : (∑ h ∈ Finset.Icc 2 J, hookCoeff h *
        (∑' a : ℤ, ((integerWindowCount (eta μ) a h : ℝ) -
          arcsineWindowMean t h a) ^ 2)) =
      ∑ h ∈ Finset.Icc 2 J, hookCoeff h * intervalEnergy μ.card h x := by
    apply Finset.sum_congr rfl
    intro h _
    rw [← intervalEnergy_eq_of_le hNc hx h, ← tsum_intervalSum_sq_eq_intervalEnergy hx h]
    congr 1
    apply tsum_congr
    intro a
    rw [← integerWindowCount_sub_arcsineWindowMean]
  rw [← hident]
  exact H

end LargestTypicalDegrees
