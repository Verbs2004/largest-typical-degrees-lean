import FiniteMayaInverse

/-!
# The actual threshold-rounded Young diagram

This file packages the concrete rounded arcsine word as a `YoungDiagram` of
size `n`, using the generic finite inverse-Maya construction.  The interval
energy estimate is then transported to the diagram's genuine Maya
perturbation.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The real vacuum position has the real vacuum profile as first difference. -/
theorem vacuumPosition_firstDiff (j : ℤ) :
    vacuumPosition (j + 1) - vacuumPosition j = vacuumProfile j := by
  have H := vacuumPositionInt_firstDiff j
  have Hc : ((vacuumPositionInt (j + 1) - vacuumPositionInt j : ℤ) : ℝ) =
      ((vacuum j : ℤ) : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) H
  push_cast at Hc
  simpa only [vacuumPosition, vacuum_cast_eq_vacuumProfile] using Hc

/-- The concrete rounded word as a finite zero-charge Maya configuration. -/
noncomputable def arcsineRoundedMayaConfiguration {n : ℕ} (hn : 1 ≤ n) :
    FiniteMayaConfiguration (arcsineEnergyRadius n) where
  word := arcsineRoundedEta n
  binary := arcsineRoundedEta_eq_zero_or_one hn
  vacuum_outside := by
    intro i hi
    have hx := arcsineRoundedPerturbation_eq_zero_of_notMem hn hi
    have hr : smoothedArcsine (arcsineScale n) i = vacuumProfile i := by
      have ht : 0 < arcsineScale n := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
      exact smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox ht
        (N := arcsineEnergyRadius n) le_rfl hi
    simp only [arcsineRoundedPerturbation, hr] at hx
    have hv := vacuum_cast_eq_vacuumProfile i
    have hx' : (arcsineRoundedEta n i : ℝ) = (vacuum i : ℝ) := by
      rw [hv]
      linarith
    exact_mod_cast hx'
  zero_charge := by
    have ht : 0 < arcsineScale n := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
    have hx := sum_arcsineRoundedPerturbation hn
    have hr := sum_smoothedArcsine_sub_vacuumProfile ht
      (N := arcsineEnergyRadius n) le_rfl
    calc
      _ = (∑ i ∈ supportBox (arcsineEnergyRadius n), arcsineRoundedPerturbation n i) +
          ∑ i ∈ supportBox (arcsineEnergyRadius n),
            (smoothedArcsine (arcsineScale n) i - vacuumProfile i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        simp only [arcsineRoundedPerturbation, vacuum_cast_eq_vacuumProfile]
        ring
      _ = 0 := by rw [hx, ← cellBox_eq_supportBox, hr]; ring

/-- Exact weighted Maya area of the concrete rounded word. -/
theorem sum_weighted_arcsineRoundedEta_sub_vacuum {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ supportBox (arcsineEnergyRadius n),
      ((i : ℝ) + 1 / 2) * ((arcsineRoundedEta n i : ℝ) - (vacuum i : ℝ))) =
        (n : ℝ) := by
  let D : ℤ → ℝ := fun j => vacuumPosition j - (arcsineRoundedPosition n j : ℝ)
  let x : ℤ → ℝ := fun j => (arcsineRoundedEta n j : ℝ) - (vacuum j : ℝ)
  have hleft : D (-(arcsineEnergyRadius n : ℤ)) = 0 := by
    dsimp [D]
    rw [arcsineRoundedPosition_eq_vacuum_of_le_neg_radius le_rfl]
    ring
  have hright : D ((arcsineEnergyRadius n : ℤ) + 1) = 0 := by
    dsimp [D]
    rw [arcsineRoundedPosition_eq_vacuum_of_ge_radius (by omega)]
    ring
  have hstep : ∀ j, D (j + 1) - D j = -x j := by
    intro j
    have hv := vacuumPosition_firstDiff j
    calc
      _ = (vacuumPosition (j + 1) - vacuumPosition j) -
          ((arcsineRoundedPosition n (j + 1) : ℝ) - (arcsineRoundedPosition n j : ℝ)) := by
        dsimp [D]
        ring
      _ = vacuumProfile j -
          ((arcsineRoundedPosition n (j + 1) : ℝ) - (arcsineRoundedPosition n j : ℝ)) := by
        rw [hv]
      _ = -x j := by
        have he : (arcsineRoundedPosition n (j + 1) : ℝ) -
            (arcsineRoundedPosition n j : ℝ) = (arcsineRoundedEta n j : ℝ) := by
          simp only [arcsineRoundedEta]
          push_cast
          ring
        rw [he]
        dsimp [x]
        rw [vacuum_cast_eq_vacuumProfile]
        ring
  have H := sum_supportBox_weighted_sub_eq_sum D x (arcsineEnergyRadius n)
    hleft hright hstep
  calc
    _ = ∑ i ∈ supportBox (arcsineEnergyRadius n), D i := H
    _ = (n : ℝ) := by
      simpa only [D, arcsinePositionBox_eq_supportBox] using
        sum_vacuum_sub_arcsineRoundedPosition n

/-- The actual threshold-rounded Young diagram. -/
noncomputable def arcsineRoundedYoungDiagram {n : ℕ} (hn : 1 ≤ n) : YoungDiagram :=
  finiteMayaDiagram (arcsineRoundedMayaConfiguration hn)

/-- Its Maya configuration is exactly the threshold-rounded word. -/
theorem eta_arcsineRoundedYoungDiagram {n : ℕ} (hn : 1 ≤ n) (i : ℤ) :
    eta (arcsineRoundedYoungDiagram hn) i = arcsineRoundedEta n i := by
  exact eta_finiteMayaDiagram (arcsineRoundedMayaConfiguration hn) i

/-- The actual threshold-rounded diagram has size `n`. -/
theorem card_arcsineRoundedYoungDiagram {n : ℕ} (hn : 1 ≤ n) :
    (arcsineRoundedYoungDiagram hn).card = n := by
  apply card_finiteMayaDiagram_of_weighted_area
  exact sum_weighted_arcsineRoundedEta_sub_vacuum hn

/-- The threshold-rounded diagram packaged with its exact rank. -/
noncomputable def arcsineRoundedYoungDiagramOf {n : ℕ} (hn : 1 ≤ n) : YoungDiagramOf n :=
  ⟨arcsineRoundedYoungDiagram hn, card_arcsineRoundedYoungDiagram hn⟩

/-- The diagram's genuine Maya perturbation is the concrete perturbation used
in the rounding construction. -/
theorem mayaPerturbation_arcsineRoundedYoungDiagram {n : ℕ} (hn : 1 ≤ n) (i : ℤ) :
    mayaPerturbation (arcsineRoundedYoungDiagram hn)
      (smoothedArcsine (arcsineScale n)) i = arcsineRoundedPerturbation n i := by
  simp only [mayaPerturbation, arcsineRoundedPerturbation]
  rw [eta_arcsineRoundedYoungDiagram hn]

/-- **Quarter-root full interval energy of the actual rounded Young
diagram.** -/
theorem abs_arcsineRoundedYoungDiagram_totalIntervalEnergy_sub_fullProfile_le_quarter
    {n : ℕ} (hn : 1 ≤ n) :
    |totalIntervalEnergy (arcsineEnergyRadius n)
        (mayaPerturbation (arcsineRoundedYoungDiagram hn)
          (smoothedArcsine (arcsineScale n))) -
      arcsineScale n * sturmianWeightedProfileEnergy| ≤
        56 * Real.sqrt (arcsineScale n) := by
  have H := abs_arcsineRounded_totalIntervalEnergy_sub_fullProfile_le_quarter hn
  have hfun : mayaPerturbation (arcsineRoundedYoungDiagram hn)
      (smoothedArcsine (arcsineScale n)) = arcsineRoundedPerturbation n :=
    funext (mayaPerturbation_arcsineRoundedYoungDiagram hn)
  rw [hfun]
  exact H

end LargestTypicalDegrees
