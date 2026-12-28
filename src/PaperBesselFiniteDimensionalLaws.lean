import BooDefectGauge
import PlancherelBesselInterface

/-!
# Positive-parameter Plancherel/Maya to Bessel finite-dimensional laws

The defect resolvent identification is transported back from finite sets of
vacuum defects to Boolean Maya coordinates.  Projective uniqueness in the
accepted interface then gives the full-law identification.
-/

noncomputable section

open scoped BigOperators Matrix ENNReal Topology Nat NNReal Classical
open Finset Filter MeasureTheory Set

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees Concentration

/-- Flipping a fixed set of sites is an involution. -/
lemma flipConfiguration_flipConfiguration {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z S : Finset ι) : flipConfiguration Z (flipConfiguration Z S) = S := by
  classical
  ext i
  by_cases hi : i ∈ Z <;> simp [mem_flipConfiguration, hi]

/-- Restricted Maya defects, flipped at the vacuum, recover exactly the
restricted Boolean Maya configuration. -/
theorem configurationToLocalBool_flip_globalWindowRestriction_mayaDefects
    (μ : YoungDiagram) (J : Finset ℤ) :
    configurationToLocalBool J
      (flipConfiguration (vacuumWindow J)
        (globalWindowRestriction J (mayaDefectSites μ))) =
      restrictBool J (mayaBool μ) := by
  funext i
  have hd := mayaBool_ne_vacuumBool_iff_mem_mayaDefectSites μ i.1
  cases hmb : mayaBool μ i.1 <;> cases hvb : vacuumBool i.1 <;>
    simp_all [configurationToLocalBool, mem_flipConfiguration,
      globalWindowRestriction, vacuumWindow, restrictBool, mayaBool, vacuumBool]
  intro hnoBeta
  rcases hd with hbeta | hgamma
  · obtain ⟨r, hr, hri⟩ := hbeta
    exact (hnoBeta r hr hri).elim
  · exact hgamma

/-- The defect and direct Boolean descriptions of the Plancherel window law
are identical. -/
theorem paperBooWindow_flip_toLocalBool (t : ℝ≥0) (J : Finset ℤ) :
    (((paperBooWindowPMF t J).map (flipConfiguration (vacuumWindow J))).map
      (configurationToLocalBool J)) = (paperPlancherelMayaPMF t).map (restrictBool J) := by
  simp only [paperBooWindowPMF, paperBooDefectPMF, paperPlancherelMayaPMF,
    poissonizedPlancherelMayaPMF, PMF.map_comp]
  congr 1
  funext Λ
  exact configurationToLocalBool_flip_globalWindowRestriction_mayaDefects Λ.2.1 J

/-- The Bessel defect law flipped back is the original Bessel window law. -/
lemma besselDefectWindow_flip_toLocalBool (x : ℝ) (J : Finset ℤ) :
    (((besselDefectWindowPMF J x).map (flipConfiguration (vacuumWindow J))).map
      (configurationToLocalBool J)) = (besselWindowPMF J x).map (configurationToLocalBool J) := by
  simp only [besselDefectWindowPMF, PMF.map_comp]
  congr 1
  funext S
  simp only [Function.comp_apply, flipConfiguration_flipConfiguration]

/-- **All paper-parameter Plancherel/Bessel finite-dimensional laws agree.** -/
theorem hasPaperBesselFiniteDimensionalLaws (t : ℝ≥0) :
    HasPaperBesselFiniteDimensionalLaws t := by
  intro J
  have hlocal := paperBooWindow_flip_toLocalBool t J
  rw [paperBooWindowPMF_eq_besselDefectWindowPMF] at hlocal
  have hb := besselDefectWindow_flip_toLocalBool (2 * (t : ℝ)) J
  have hpmf : (paperPlancherelMayaPMF t).map (restrictBool J) =
      (besselWindowPMF J (2 * (t : ℝ))).map (configurationToLocalBool J) :=
    hlocal.symm.trans hb
  change (paperPlancherelMayaPMF t).toMeasure.map (restrictBool J) =
    ((besselWindowPMF J (2 * (t : ℝ))).map (configurationToLocalBool J)).toMeasure
  rw [PMF.toMeasure_map _ _ (measurable_restrictBool J), hpmf]

/-- **Positive-parameter full Plancherel/Maya--Bessel identification.** -/
theorem paperPlancherelMaya_toMeasure (t : ℝ≥0) :
    (paperPlancherelMayaPMF t).toMeasure =
      (besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure :=
  paperPlancherelMaya_toMeasure_of_finiteDimensional t
    (hasPaperBesselFiniteDimensionalLaws t)

end LargestTypicalDegrees.PlancherelMaya
