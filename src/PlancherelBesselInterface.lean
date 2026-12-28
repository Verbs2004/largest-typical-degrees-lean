import BesselVacuumLaw

/-!
# Paper-parameter Plancherel--Bessel interface

For paper parameter `t`, the Poisson rate is `t^2` and the Bessel argument is
`2*t`.  This file states the remaining finite-dimensional identification with
exactly those conventions.  Projective uniqueness reduces it to equality of
the full laws.  No positive-`t` identification is asserted unconditionally.
-/

noncomputable section

open scoped BigOperators Matrix ENNReal Topology Nat NNReal Classical
open Finset MeasureTheory Filter Set

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees Concentration

/-- Poissonized Plancherel Maya law with the paper's Poisson rate `t^2`. -/
noncomputable def paperPlancherelMayaPMF (t : ℝ≥0) : PMF (ℤ → Bool) :=
  poissonizedPlancherelMayaPMF (t ^ 2)

/-- The remaining BOO input: every finite coordinate restriction of the actual
Plancherel Maya law is the corresponding actual Bessel-window law. -/
def HasPaperBesselFiniteDimensionalLaws (t : ℝ≥0) : Prop :=
  ∀ J : Finset ℤ,
    (paperPlancherelMayaPMF t).toMeasure.map (restrictBool J) =
      besselFiniteDimensionalLaws (2 * (t : ℝ)) J

/-- **Conditional reduction, not the positive-`t` BOO theorem.**  If all actual
finite-dimensional Plancherel/Bessel laws agree, projective uniqueness gives
equality on the full bilateral configuration space. -/
theorem paperPlancherelMaya_toMeasure_of_finiteDimensional
    (t : ℝ≥0) (h : HasPaperBesselFiniteDimensionalLaws t) :
    (paperPlancherelMayaPMF t).toMeasure =
      (besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure := by
  apply measure_eq_besselInfiniteVolumeMeasure_of_isProjectiveLimit
  intro J
  exact h J

/-- Under the same explicitly stated finite-dimensional input, the Bessel law
inherits the ordinary finite-perturbation, zero-charge Maya support theorem. -/
theorem ae_isOrdinaryMaya_bessel_of_finiteDimensional
    (t : ℝ≥0) (h : HasPaperBesselFiniteDimensionalLaws t) :
    ∀ᵐ η ∂(besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure,
      IsOrdinaryMaya η := by
  rw [← paperPlancherelMaya_toMeasure_of_finiteDimensional t h]
  exact ae_isOrdinaryMaya (t ^ 2)

/-- The paper-parameter formulation of the proved vacuum endpoint. -/
theorem paperPlancherelMaya_toMeasure_zero :
    (paperPlancherelMayaPMF 0).toMeasure = (besselInfiniteVolumeMeasure 0).toMeasure := by
  simpa [paperPlancherelMayaPMF] using poissonizedPlancherelMaya_toMeasure_zero

/-- The finite-dimensional hypothesis is itself discharged at `t = 0`. -/
theorem hasPaperBesselFiniteDimensionalLaws_zero :
    HasPaperBesselFiniteDimensionalLaws 0 := by
  intro J
  change (poissonizedPlancherelMayaPMF ((0 : ℝ≥0) ^ 2)).toMeasure.map
    (restrictBool J) = besselFiniteDimensionalLaws (2 * ((0 : ℝ≥0) : ℝ)) J
  norm_num only [pow_two, zero_mul, NNReal.coe_zero, mul_zero]
  rw [poissonizedPlancherelMayaPMF_zero, PMF.toMeasure_pure,
    Measure.map_dirac, besselFiniteDimensionalLaws_zero]

end LargestTypicalDegrees.PlancherelMaya
