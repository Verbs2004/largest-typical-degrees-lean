import ArcsineProfile
import GeneralHookProbability

/-!
# Arcsine-parametrized general-lag Sturmian hook densities

The local probability is continuous and interval-integrable, including at
half-integer values of `k*p`, where `Int.round` itself is discontinuous.
-/

noncomputable section

open Set Function Filter MeasureTheory MeasureTheory.Measure
open scoped Pointwise Topology ENNReal BigOperators Real Nat

namespace LargestTypicalDegrees

/-- Distance to the nearest integer is the norm on the unit additive circle. -/
lemma integerDist_eq_addCircle_norm (x : ℝ) :
    integerDist x = ‖(x : AddCircle (1 : ℝ))‖ := by
  rw [AddCircle.norm_eq]
  simp [integerDist]

/-- Continuity of distance to the integers, with no case split at ties. -/
theorem continuous_integerDist : Continuous integerDist := by
  have hcont : Continuous (fun x : ℝ => ‖(x : AddCircle (1 : ℝ))‖) :=
    continuous_norm.comp (AddCircle.continuous_mk' 1)
  exact hcont.congr (fun x => (integerDist_eq_addCircle_norm x).symm)

/-- For each fixed lag, the Sturmian hook density is continuous in its density
parameter. -/
theorem continuous_sturmHookDensity (k : ℕ) :
    Continuous (fun p : ℝ => sturmHookDensity p k) := by
  unfold sturmHookDensity
  exact (continuous_id.min (continuous_const.sub continuous_id)).min
    (continuous_integerDist.comp (continuous_const.mul continuous_id))

/-- Nonnegativity of the hook density on probability parameters. -/
theorem sturmHookDensity_nonneg {p : ℝ} (k : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ sturmHookDensity p k := by
  exact le_min (le_min hp0 (by linarith)) (abs_nonneg _)

/-- Exact probability of a lag-`k` hole--particle event at every point of the
extended arcsine profile. -/
theorem sturmLaw_real_hookEvent_arcsine (k : ℕ) (x : ℝ) :
    (sturmLaw (arcsineDensity x)).real (hookEvent k) =
      sturmHookDensity (arcsineDensity x) k := by
  exact sturmLaw_real_hookEvent k (arcsineDensity_nonneg x) (arcsineDensity_le_one x)

/-- The arcsine-parametrized local hook density is globally continuous. -/
theorem continuous_arcsine_sturmHookDensity (k : ℕ) :
    Continuous (fun x : ℝ => sturmHookDensity (arcsineDensity x) k) :=
  (continuous_sturmHookDensity k).comp continuous_arcsineDensity

/-- The actual local-probability integrand is continuous. -/
theorem continuous_sturmLaw_real_hookEvent_arcsine (k : ℕ) :
    Continuous (fun x : ℝ => (sturmLaw (arcsineDensity x)).real (hookEvent k)) := by
  apply (continuous_arcsine_sturmHookDensity k).congr
  intro x
  exact (sturmLaw_real_hookEvent_arcsine k x).symm

/-- Interval integrability needed for every fixed-lag hook-count limit. -/
theorem intervalIntegrable_sturmLaw_real_hookEvent_arcsine (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ =>
      (sturmLaw (arcsineDensity x)).real (hookEvent k)) volume a b :=
  (continuous_sturmLaw_real_hookEvent_arcsine k).intervalIntegrable a b

end LargestTypicalDegrees
