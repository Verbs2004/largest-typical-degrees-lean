import GlobalNearMaximizerResidual
import CentralCrystallizationDischarged

/-!
# Vacuum/arcsine cumulative-discrepancy bridge

At an integer boundary where the arcsine reference position is vacuum, the
vacuum cumulative discrepancy used by the central capstone is exactly the
arcsine cumulative discrepancy controlled by the global height.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter Asymptotics

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Two bilateral sequences are equal if they agree at one base point and have
the same one-step recurrence. -/
theorem eq_of_step_eq_and_eq_base {f g : ℤ → ℝ} {base : ℤ}
    (hbase : f base = g base) (hstep : ∀ j, f (j + 1) - f j = g (j + 1) - g j) :
    f = g := by
  funext j
  by_cases hj : base ≤ j
  · induction j, hj using Int.le_induction with
    | base => exact hbase
    | succ j hj ih =>
        have H := hstep j
        linarith
  · have hj' : j ≤ base := by omega
    clear hj
    induction j, hj' using Int.le_induction_down with
    | base => exact hbase
    | pred j hj ih =>
        have H := hstep (j - 1)
        have hcomm : j - 1 + 1 = j := by omega
        rw [hcomm] at H
        have ih' := ih
        linarith

/-- Subtraction of bilateral partial sums. -/
theorem realPartialSums_sub (y z : ℤ → ℝ) (j : ℤ) :
    realPartialSums (fun i => y i - z i) j = realPartialSums y j - realPartialSums z j := by
  cases j with
  | ofNat n => simp [realPartialSums, Finset.sum_sub_distrib]
  | negSucc n =>
      simp only [realPartialSums, Finset.sum_sub_distrib]
      ring

/-- Cumulative discrepancy is linear in the sequence. -/
theorem cumulativeDiscrepancy_sub (y z : ℤ → ℝ) (N : ℕ) (j : ℤ) :
    cumulativeDiscrepancy (fun i => y i - z i) N j =
      cumulativeDiscrepancy y N j - cumulativeDiscrepancy z N j := by
  unfold cumulativeDiscrepancy
  rw [realPartialSums_sub, realPartialSums_sub]
  ring

/-- The base radius does not matter when it contains the sequence's support. -/
theorem cumulativeDiscrepancy_eq_of_le {x : ℤ → ℝ} {N M : ℕ} (hNM : N ≤ M)
    (hx : ∀ i ∉ supportBox N, x i = 0) :
    cumulativeDiscrepancy x N = cumulativeDiscrepancy x M := by
  let h : ℕ := M - N
  have heq : -(M : ℤ) - 1 + (h : ℤ) = -(N : ℤ) - 1 := by
    dsimp [h]
    have hNM' : (N : ℤ) ≤ (M : ℤ) := by exact_mod_cast hNM
    push_cast
    omega
  have H := intervalSum_eq_realPartialSums_diff x (-(M : ℤ) - 1) h
  rw [heq] at H
  have hz : intervalSum x (-(M : ℤ) - 1) h = 0 := by
    unfold intervalSum
    apply Finset.sum_eq_zero
    intro i hi
    apply hx
    simp only [supportBox, mem_Icc, not_and_or, not_le]
    left
    simp only [mem_Ico] at hi
    omega
  rw [hz] at H
  unfold cumulativeDiscrepancy
  funext j
  have Hbase : realPartialSums x (-(N : ℤ) - 1) = realPartialSums x (-(M : ℤ) - 1) := by
    linarith
  rw [Hbase]

/-- One-step recurrence of the vacuum Maya discrepancy. -/
theorem mayaCumulativeDiscrepancy_step (μ : YoungDiagram) (j : ℤ) :
    mayaCumulativeDiscrepancy μ (j + 1) - mayaCumulativeDiscrepancy μ j =
      (eta μ j : ℝ) - vacuumProfile j := by
  by_cases hj : -(μ.card : ℤ) ≤ j
  · have H := sum_Ico_eq_mayaCumulativeDiscrepancy_sub μ hj (show j ≤ j + 1 by omega)
    have hset : Finset.Ico j (j + 1) = {j} := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hset] at H
    simpa only [Finset.sum_singleton, vacuum_cast_eq_vacuumProfile] using H.symm
  · have hj' : j + 1 ≤ -(μ.card : ℤ) := by omega
    have hz1 : mayaCumulativeDiscrepancy μ j = 0 := by
      unfold mayaCumulativeDiscrepancy
      rw [Finset.Ico_eq_empty (show ¬-(μ.card : ℤ) < j by omega)]
      simp
    have hz2 : mayaCumulativeDiscrepancy μ (j + 1) = 0 := by
      unfold mayaCumulativeDiscrepancy
      rw [Finset.Ico_eq_empty (show ¬-(μ.card : ℤ) < j + 1 by omega)]
      simp
    have heta : eta μ j = vacuum j := by
      apply eta_eq_vacuum_of_notMem_siteBox_card
      simp only [siteBox, mem_Icc, not_and_or, not_le]
      left
      omega
    rw [hz1, hz2, heta, vacuum_cast_eq_vacuumProfile]
    ring

/-- The vacuum Maya discrepancy is the centered cumulative discrepancy on the
cardinality box. -/
theorem mayaCumulativeDiscrepancy_eq_cumulative_vacuum (μ : YoungDiagram) :
    mayaCumulativeDiscrepancy μ = cumulativeDiscrepancy
      (fun i => (eta μ i : ℝ) - vacuumProfile i) μ.card := by
  let y : ℤ → ℝ := fun i => (eta μ i : ℝ) - vacuumProfile i
  apply eq_of_step_eq_and_eq_base (base := -(μ.card : ℤ) - 1)
  · simp [cumulativeDiscrepancy, mayaCumulativeDiscrepancy]
  · intro j
    rw [mayaCumulativeDiscrepancy_step, cumulativeDiscrepancy_step]

/-- Centered cumulative discrepancy of the arcsine reference is its position
minus vacuum position. -/
theorem cumulativeDiscrepancy_arcsineReference_eq_position
    {t : ℝ} (ht : 0 < t) {N : ℕ}
    (hN : (arcsineRoundedLaw t).radius ≤ N) :
    cumulativeDiscrepancy (fun i => smoothedArcsine t i - vacuumProfile i) N =
      fun j => boundedLawPosition (arcsineRoundedLaw t) j - vacuumPosition j := by
  apply eq_of_step_eq_and_eq_base (base := -(N : ℤ) - 1)
  · have hj : -(N : ℤ) - 1 ≤ -((arcsineRoundedLaw t).radius : ℤ) := by
      have hN' : ((arcsineRoundedLaw t).radius : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
      omega
    have H := boundedLawPosition_eq_vacuum_of_le_neg (arcsineRoundedLaw t)
      (symmetric_arcsineRoundedLaw t) hj
    simp [cumulativeDiscrepancy, H, vacuumPosition]
  · intro j
    rw [cumulativeDiscrepancy_step]
    have hp := boundedLawPosition_arcsine_firstDiff ht j
    have hv := vacuumPosition_firstDiff j
    linarith

/-- General boundary identification: if the arcsine position is vacuum at `j`,
then the two cumulative discrepancies agree at `j`. -/
theorem mayaCumulativeDiscrepancy_eq_arcsine_of_reference_vacuum
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram) {N : ℕ}
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card)
    {j : ℤ} (hj : boundedLawPosition (arcsineRoundedLaw t) j = vacuumPosition j) :
    mayaCumulativeDiscrepancy μ j =
      cumulativeDiscrepancy (mayaPerturbation μ (smoothedArcsine t)) N j := by
  let x := mayaPerturbation μ (smoothedArcsine t)
  let y : ℤ → ℝ := fun i => (eta μ i : ℝ) - vacuumProfile i
  let z : ℤ → ℝ := fun i => smoothedArcsine t i - vacuumProfile i
  obtain ⟨hx, _⟩ := mayaPerturbation_supportBox_arcsine ht μ hrow hcol hN hNc
  have hz : ∀ i ∉ supportBox N, z i = 0 := by
    intro i hi
    exact sub_eq_zero.mpr (smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox ht hN hi)
  have hy : ∀ i ∉ supportBox N, y i = 0 := by
    intro i hi
    have hxx : x i = 0 := hx i hi
    have hzz : z i = 0 := hz i hi
    have hxy : x i = y i - z i := by
      dsimp [x, y, z, mayaPerturbation]
      ring
    rw [hxy, hzz] at hxx
    linarith
  have hsub := cumulativeDiscrepancy_sub y z N j
  have hxy : x = fun i => y i - z i := by
    funext i
    dsimp [x, y, z, mayaPerturbation]
    ring
  have hpos := cumulativeDiscrepancy_arcsineReference_eq_position ht hN
  have hzj : cumulativeDiscrepancy z N j = 0 := by
    rw [hpos]
    exact sub_eq_zero.mpr hj
  have hyN : cumulativeDiscrepancy y N j = mayaCumulativeDiscrepancy μ j := by
    rw [cumulativeDiscrepancy_eq_of_le hNc hy, ← mayaCumulativeDiscrepancy_eq_cumulative_vacuum]
  change mayaCumulativeDiscrepancy μ j = cumulativeDiscrepancy x N j
  rw [hxy, hsub, hzj, hyN]
  ring

/-- Right integer arcsine boundary. -/
theorem mayaCumulativeDiscrepancy_eq_arcsine_of_ceil
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram) {N : ℕ}
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card) :
    mayaCumulativeDiscrepancy μ (⌈2 * t⌉) =
      cumulativeDiscrepancy (mayaPerturbation μ (smoothedArcsine t)) N (⌈2 * t⌉) := by
  exact mayaCumulativeDiscrepancy_eq_arcsine_of_reference_vacuum ht μ hrow hcol hN hNc
    (boundedLawPosition_arcsine_eq_vacuum_of_ceil_le ht le_rfl)

/-- Left integer arcsine boundary. -/
theorem mayaCumulativeDiscrepancy_eq_arcsine_of_neg_ceil
    {t : ℝ} (ht : 0 < t) (μ : YoungDiagram) {N : ℕ}
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card) :
    mayaCumulativeDiscrepancy μ (-⌈2 * t⌉) =
      cumulativeDiscrepancy (mayaPerturbation μ (smoothedArcsine t)) N (-⌈2 * t⌉) := by
  exact mayaCumulativeDiscrepancy_eq_arcsine_of_reference_vacuum ht μ hrow hcol hN hNc
    (boundedLawPosition_arcsine_eq_vacuum_of_le_neg_ceil ht le_rfl)

end LargestTypicalDegrees

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The integer arcsine boundary as a natural number. -/
noncomputable def arcsineBoundary (t : ℝ) : ℕ := (⌈2 * t⌉).toNat

/-- The integer cast of the boundary is exactly the real ceiling. -/
theorem cast_arcsineBoundary {t : ℝ} (ht : 0 < t) :
    (arcsineBoundary t : ℤ) = ⌈2 * t⌉ := by
  unfold arcsineBoundary
  exact Int.toNat_of_nonneg (Int.ceil_nonneg (by positivity))

/-- The boundary is also the natural ceiling. -/
theorem arcsineBoundary_eq_natCeil (t : ℝ) :
    arcsineBoundary t = ⌈2 * t⌉₊ := Int.ceil_toNat _

/-- The boundary lies inside the padded arcsine-law radius. -/
theorem arcsineBoundary_le_radius {t : ℝ} (ht : 0 < t) :
    arcsineBoundary t ≤ (arcsineRoundedLaw t).radius := by
  have hr : 2 * t ≤ ((arcsineRoundedLaw t).radius : ℝ) := by
    change 2 * t ≤ ((arcsineRoundingRadius t : ℕ) : ℝ)
    unfold arcsineRoundingRadius roundingBoxRadius
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * t)]
    have H := Nat.le_ceil (2 * t)
    push_cast
    linarith
  have hi : ⌈2 * t⌉ ≤ ((arcsineRoundedLaw t).radius : ℤ) := Int.ceil_le.mpr hr
  have hreal : ((arcsineBoundary t : ℤ) : ℝ) ≤ ((arcsineRoundedLaw t).radius : ℝ) := by
    rw [cast_arcsineBoundary ht]
    exact_mod_cast hi
  exact_mod_cast hreal

end LargestTypicalDegrees
