import LargestTypicalDegreesIntegration
import HookLengthLog
import ReferenceAsymptotics

/-!
# Exact hook energy and its Stirling defect

This module joins the actual standard-tableau hook-length formula to the finite
Maya/profile energy.  It contains no asymptotic hypotheses: the only error is
the explicit logarithmic Stirling defect.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

/-- The paper's `Y(eta)` at the scale `sqrt |μ|`, evaluated on the actual Maya
configuration of a finite Young diagram. -/
noncomputable def rescaledMayaEnergy (μ : YoungDiagram) : ℝ :=
  profileEnergy (cellBox μ.card) (Real.sqrt (μ.card : ℝ))
    (fun i => (eta μ i : ℝ))

/-- The exact vacuum linear term is the cardinality of the diagram. -/
lemma rescaledMayaEnergy_linear_sum (μ : YoungDiagram) :
    (∑ i ∈ cellBox μ.card, ((i : ℝ) + 1 / 2) *
      ((eta μ i : ℝ) - vacuumProfile i)) = (μ.card : ℝ) := by
  simpa only [← vacuum_cast_eq_vacuumProfile, cellBox_eq_supportBox,
    siteBox_eq_supportBox] using
    maya_size_etaBox μ

/-- The subtype and finite-set forms of the logarithmic hook sum agree. -/
lemma sum_cellSubtype_logHook_eq (μ : YoungDiagram) :
    (∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2 : ℝ)) =
      ∑ rc ∈ μ.cells, Real.log (hookLength μ rc.1 rc.2 : ℝ) := by
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach μ.cells
    (fun rc : ℕ × ℕ => Real.log (hookLength μ rc.1 rc.2 : ℝ))

/-- Evaluate every term except the logarithmic hook sum in the rescaled Maya
energy.  This identity also holds for the empty diagram. -/
theorem rescaledMayaEnergy_eq (μ : YoungDiagram) :
    rescaledMayaEnergy μ =
      (μ.card : ℝ) - (μ.card : ℝ) * Real.log (μ.card : ℝ) +
        2 * ∑ rc ∈ μ.cells, Real.log (hookLength μ rc.1 rc.2 : ℝ) := by
  rw [rescaledMayaEnergy, profileEnergy_eta_eq_linear_add_hookSum,
    rescaledMayaEnergy_linear_sum, sum_cellSubtype_logHook_eq]
  rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.log_sqrt (Nat.cast_nonneg _)]
  ring

/-- The leading factorial expression occurring between the Plancherel
information and the rescaled Maya energy. -/
noncomputable def factorialLinearDefect (n : ℕ) : ℝ :=
  (n : ℝ) * Real.log (n : ℝ) - n - Real.log (n.factorial : ℝ)

/-- Exact hook-energy identity: no Stirling approximation has yet been made. -/
theorem tableauInformation_eq_rescaledMayaEnergy_add_defect (μ : YoungDiagram) :
    tableauInformation μ = rescaledMayaEnergy μ + factorialLinearDefect μ.card := by
  rw [tableauInformation_eq_two_log_hookProduct, rescaledMayaEnergy_eq,
    factorialLinearDefect]
  ring

/-- Stirling's formula makes the defect completely explicit. -/
theorem tableauInformation_eq_rescaledMayaEnergy_stirling {μ : YoungDiagram}
    (hμ : 0 < μ.card) :
    tableauInformation μ = rescaledMayaEnergy μ -
      (Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
        stirlingLogError μ.card) := by
  rw [tableauInformation_eq_rescaledMayaEnergy_add_defect,
    factorialLinearDefect, log_factorial_eq_main_add_stirlingLogError hμ]
  ring

/-- An explicit logarithmic bound for the difference between Plancherel
information and the finite Maya energy. -/
theorem abs_tableauInformation_sub_rescaledMayaEnergy_le {μ : YoungDiagram}
    (hμ : 0 < μ.card) :
    |tableauInformation μ - rescaledMayaEnergy μ| ≤
      Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
        1 / (12 * (μ.card : ℝ)) := by
  rw [tableauInformation_eq_rescaledMayaEnergy_stirling hμ]
  have hn : (1 : ℝ) ≤ (μ.card : ℝ) := by exact_mod_cast hμ
  have hlogn : 0 ≤ Real.log (μ.card : ℝ) := Real.log_nonneg hn
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.pi_gt_three])
  have herr0 := stirlingLogError_nonneg hμ
  have herr1 := stirlingLogError_le hμ
  have hneg : -(Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
      stirlingLogError μ.card) ≤ 0 := by linarith
  rw [show rescaledMayaEnergy μ -
      (Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
        stirlingLogError μ.card) - rescaledMayaEnergy μ =
      -(Real.log (μ.card : ℝ) / 2 + Real.log (2 * Real.pi) / 2 +
        stirlingLogError μ.card) by ring,
    abs_of_nonpos hneg]
  linarith

end LargestTypicalDegrees
