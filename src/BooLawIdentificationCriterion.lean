/-
Exact criteria for the Plancherel/Maya--Bessel law identification.

The countable L-ensemble generating function is equivalent to the actual
finite-dimensional identification and to full projective-law equality.  No
positive-`t` instance of either criterion is asserted here.
-/
import BooFiniteSetCorrelations

noncomputable section

open scoped BigOperators Matrix ENNReal Nat NNReal Classical
open Finset MeasureTheory Filter Set

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees Concentration

/-- Local vacuum flips are injective on finite defect configurations. -/
lemma localFlipVacuum_injective (J : Finset ℤ) :
    Function.Injective (localFlipVacuum J) := by
  intro S T h
  ext i
  have hi := congrFun h i
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
    simp [localFlipVacuum, hiS, hiT] at hi ⊢

/-- Recover the defect-window equality from the original Boolean finite-
dimensional law identification. -/
theorem paperPlancherelDefectWindow_eq_bessel_of_finiteDimensional
    {t : ℝ≥0} (h : HasPaperBesselFiniteDimensionalLaws t) (J : Finset ℤ) :
    (paperPlancherelDefectPMF t).map (restrictToWindow J) =
      besselDefectWindowPMF J (2 * (t : ℝ)) := by
  have hpmf : (paperPlancherelMayaPMF t).map (restrictBool J) =
      (besselWindowPMF J (2 * (t : ℝ))).map (configurationToLocalBool J) := by
    apply PMF.toMeasure_injective
    rw [← PMF.toMeasure_map _ _ (measurable_restrictBool J)]
    exact h J
  apply pmf_map_injective_of_injective (localFlipVacuum J) (localFlipVacuum_injective J)
  have hleft :
      (((paperPlancherelDefectPMF t).map (restrictToWindow J)).map (localFlipVacuum J)) =
        (paperPlancherelMayaPMF t).map (restrictBool J) := by
    rw [PMF.map_comp, paperPlancherelMayaPMF_eq_map_flipVacuum, PMF.map_comp]
    congr 1
    funext S
    exact (restrictBool_flipVacuum J S).symm
  have hright :
      (besselDefectWindowPMF J (2 * (t : ℝ))).map (localFlipVacuum J) =
        (besselWindowPMF J (2 * (t : ℝ))).map (configurationToLocalBool J) := by
    unfold besselDefectWindowPMF
    rw [PMF.map_comp]
    congr 1
    funext S
    exact localFlipVacuum_flipConfiguration J S
  calc
    _ = (paperPlancherelMayaPMF t).map (restrictBool J) := hleft
    _ = _ := hpmf
    _ = _ := hright.symm

/-- The finite-dimensional identification also implies the defect generating
property, so the earlier conditional transport is an equivalence. -/
theorem hasPaperBooDefectGenerating_of_finiteDimensional
    {t : ℝ≥0} (h : HasPaperBesselFiniteDimensionalLaws t) :
    HasPaperBooDefectGenerating t := by
  intro J
  rw [paperPlancherelDefectWindow_eq_bessel_of_finiteDimensional h J]
  exact hasProjectionGenerating_besselDefect_booCorrelation J (t : ℝ)

/-- Exact countable generating-function criterion for the actual finite-
dimensional Plancherel/Bessel laws. -/
theorem hasBooFiniteSetGenerating_iff_finiteDimensionalLaws (t : ℝ≥0) :
    HasBooFiniteSetGenerating t ↔ HasPaperBesselFiniteDimensionalLaws t := by
  constructor
  · intro h
    apply hasPaperBesselFiniteDimensionalLaws_of_defectGenerating
    apply (hasPaperBooDefectGenerating_iff_atomSeries t).mpr
    exact (hasBooFiniteSetGenerating_iff_atomSeries t).mp h
  · intro h
    apply (hasBooFiniteSetGenerating_iff_atomSeries t).mpr
    apply (hasPaperBooDefectGenerating_iff_atomSeries t).mp
    exact hasPaperBooDefectGenerating_of_finiteDimensional h

/-- The finite-dimensional and full-law formulations are equivalent by the
accepted projective limit and uniqueness theorem. -/
theorem hasPaperBesselFiniteDimensionalLaws_iff_toMeasure (t : ℝ≥0) :
    HasPaperBesselFiniteDimensionalLaws t ↔
      (paperPlancherelMayaPMF t).toMeasure =
        (besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure := by
  constructor
  · exact paperPlancherelMaya_toMeasure_of_finiteDimensional t
  · intro h J
    rw [h]
    exact isProjectiveLimit_besselInfiniteVolumeMeasure (2 * (t : ℝ)) J

/-- **Exact projective-law criterion.**  Proving the all-subsets BOO generating
series is precisely what remains for the full positive-`t` identification. -/
theorem hasBooFiniteSetGenerating_iff_toMeasure (t : ℝ≥0) :
    HasBooFiniteSetGenerating t ↔
      (paperPlancherelMayaPMF t).toMeasure =
        (besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure :=
  (hasBooFiniteSetGenerating_iff_finiteDimensionalLaws t).trans
    (hasPaperBesselFiniteDimensionalLaws_iff_toMeasure t)

/-- Required-site form of the same exact projective-law criterion. -/
theorem hasBooFiniteSetRequiredCorrelations_iff_toMeasure (t : ℝ≥0) :
    HasBooFiniteSetRequiredCorrelations t ↔
      (paperPlancherelMayaPMF t).toMeasure =
        (besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure :=
  (hasBooFiniteSetGenerating_iff_requiredCorrelations t).symm.trans
    (hasBooFiniteSetGenerating_iff_toMeasure t)

end LargestTypicalDegrees.PlancherelMaya
