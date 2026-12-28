import HookCounts
import SturmianHookProbability
import RemovableCornerIntegral

/-!
# Local hook-count interfaces

This module joins the exact finite Maya count of removable corners to the
canonical Sturmian adjacent-pair law and evaluates the latter's arcsine-profile
integral.  The weak-limit theorem that turns these local identities into an
asymptotic count is a separate input and is not asserted here.
-/

noncomputable section

open Set Function Filter MeasureTheory MeasureTheory.Measure Finset
open scoped Pointwise Topology ENNReal BigOperators Real Nat

namespace LargestTypicalDegrees.LocalHooks

open LargestTypicalDegrees.ExactEvaluations

attribute [local instance] Classical.propDecidable

lemma arcsineDensity_nonneg (x : ℝ) : 0 ≤ arcsineDensity x :=
  div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le

lemma arcsineDensity_le_one (x : ℝ) : arcsineDensity x ≤ 1 := by
  unfold arcsineDensity
  exact (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)

/-- The canonical Sturmian adjacent-pair probability is exactly the local
removable-corner density used in the profile integral. -/
theorem sturmLaw_real_adjacentHookEvent_arcsine (x : ℝ) :
    (sturmLaw (arcsineDensity x)).real adjacentHookEvent =
      removableCornerDensity (arcsineDensity x) := by
  exact sturmLaw_real_adjacentHookEvent (arcsineDensity_nonneg x) (arcsineDensity_le_one x)

/-- The integrated probability of an adjacent hole--particle pair under the
arcsine-parametrized Sturmian laws is exactly `4 / π`. -/
theorem integral_sturmLaw_real_adjacentHookEvent_arcsine :
    (∫ x in (-2 : ℝ)..2, (sturmLaw (arcsineDensity x)).real adjacentHookEvent) = 4 / π := by
  calc
    (∫ x in (-2 : ℝ)..2, (sturmLaw (arcsineDensity x)).real adjacentHookEvent) =
        ∫ x in (-2 : ℝ)..2, removableCornerDensity (arcsineDensity x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact sturmLaw_real_adjacentHookEvent_arcsine x
    _ = 4 / π := integral_removableCornerDensity_arcsine

/-- Adjacent Maya inversions, with the particle immediately to the right of
the hole. -/
def adjacentMayaPairs (μ : YoungDiagram) : Finset (ℤ × ℤ) := by
  classical
  exact ((siteBox μ.card) ×ˢ (siteBox μ.card)).filter fun p =>
    p.1 = p.2 + 1 ∧ particle μ p.1 ∧ hole μ p.2

/-- Length-one Maya hook pairs are precisely adjacent hole--particle pairs. -/
theorem mayaHookPairs_one_eq_adjacentMayaPairs (μ : YoungDiagram) :
    mayaHookPairs μ 1 = adjacentMayaPairs μ := by
  classical
  ext p
  rcases p with ⟨i, j⟩
  simp only [mayaHookPairs, adjacentMayaPairs, Finset.mem_filter,
    mem_inversionFinset_card, Finset.mem_product]
  constructor
  · rintro ⟨⟨hij, hp, hh⟩, hdist⟩
    have hbox : (i, j) ∈ siteBox μ.card ×ˢ siteBox μ.card :=
      mayaPair_mem_siteBox_card μ ⟨(i, j), hij, hp, hh⟩
    have hnonneg : 0 ≤ i - j := by omega
    have hid : i = j + 1 := by omega
    exact ⟨Finset.mem_product.mp hbox, hid, hp, hh⟩
  · rintro ⟨hbox, hid, hp, hh⟩
    have hij : j < i := by omega
    refine ⟨⟨hij, hp, hh⟩, ?_⟩
    subst i
    simp

/-- Exact finite removable-corner count by adjacent Maya pairs. -/
theorem hookCount_one_eq_card_adjacentMayaPairs (μ : YoungDiagram) :
    hookCount μ 1 = (adjacentMayaPairs μ).card := by
  rw [hookCount_eq_card_mayaHookPairs, mayaHookPairs_one_eq_adjacentMayaPairs]

end LargestTypicalDegrees.LocalHooks
