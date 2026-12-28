/-
Summability along each positive diagonal of the squared Bessel projection.
-/
import BesselCorrelationAssembly
import BesselExteriorTail

open scoped BigOperators Topology Nat Real
open Filter MeasureTheory Set

namespace LargestTypicalDegrees

open PlancherelMaya

/-- The squared projection entries on every strictly positive diagonal are
summable.  Each entry is bounded by the off-diagonal defect in its row. -/
theorem summable_besselLagCorrelation_diagonal (t : ℝ) (h : ℕ) :
    Summable (fun j : ℤ => besselProjection (j + ((h + 1 : ℕ) : ℤ)) j t ^ 2) := by
  let lag : ℤ := ((h + 1 : ℕ) : ℤ)
  let d : ℤ → ℝ := besselDefectProbability (2 * t)
  have hd : Summable (fun j : ℤ => d (j + lag)) := by
    have he : Summable (d ∘ (Equiv.addRight lag)) :=
      (Equiv.addRight lag).summable_iff.2 (summable_besselDefectProbability (2 * t))
    simpa only [Function.comp_def, Equiv.coe_addRight, d] using he
  apply Summable.of_nonneg_of_le (f := fun j : ℤ => d (j + lag))
  · intro j
    exact sq_nonneg _
  · intro j
    have hpq : j + lag ≠ j := by
      dsimp [lag]
      omega
    have hs := sum_besselProjection_sq_le_defect (j + lag) t {j} (by simp [hpq])
    simpa only [Finset.sum_singleton, d] using hs
  · exact hd

end LargestTypicalDegrees
