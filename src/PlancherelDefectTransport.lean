/-
Plancherel vacuum defects and finite-window Maya/Bessel transport.

The countable generating property below is an explicit remaining hypothesis,
not an asserted theorem.  When it holds, finite generating-determinant
uniqueness identifies the actual Plancherel and Bessel Boolean marginals.
-/
import BooBesselDefectWindow
import BooLPartitionFunction
import PlancherelBesselInterface

noncomputable section

open scoped BigOperators Matrix ENNReal Nat NNReal Classical
open Finset MeasureTheory Filter Set

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees Concentration

/-- Vacuum defects of a ranked Young diagram. -/
noncomputable def rankedMayaDefects (Λ : AllYoungDiagrams) : Finset ℤ :=
  mayaDefectSites Λ.2.1

lemma mayaDefectSites_subset_siteBox (μ : YoungDiagram) :
    mayaDefectSites μ ⊆ siteBox μ.card := by
  intro i hi
  rw [← filter_eta_ne_vacuum_eq_mayaDefectSites μ] at hi
  exact (Finset.mem_filter.mp hi).1

/-- Membership in the modified-Frobenius defect set is exactly a Boolean
vacuum difference, without restriction to the canonical Maya box. -/
lemma mem_mayaDefectSites_iff_mayaBool_ne (μ : YoungDiagram) (i : ℤ) :
    i ∈ mayaDefectSites μ ↔ mayaBool μ i ≠ vacuumBool i := by
  by_cases hi : i ∈ siteBox μ.card
  · have h := congrArg (fun S : Finset ℤ => i ∈ S)
      (filter_eta_ne_vacuum_eq_mayaDefectSites μ)
    simp only [Finset.mem_filter, hi, true_and] at h
    rw [← h, eta_eq_mayaBool_toNat, vacuum_eq_vacuumBool_toNat]
    cases hb : mayaBool μ i <;> cases hv : vacuumBool i <;> simp
  · have hb := mayaBool_eq_vacuumBool_of_notMem_siteBox_card hi
    have hd : i ∉ mayaDefectSites μ := fun h => hi (mayaDefectSites_subset_siteBox μ h)
    simp [hb, hd]

/-- The Maya configuration is precisely the vacuum flipped at its defect set. -/
theorem mayaBool_eq_flipVacuum_mayaDefectSites (μ : YoungDiagram) :
    mayaBool μ = flipVacuum (mayaDefectSites μ) := by
  funext i
  by_cases hi : i ∈ mayaDefectSites μ
  · have hne := (mem_mayaDefectSites_iff_mayaBool_ne μ i).mp hi
    simp only [flipVacuum, hi, if_pos]
    cases hb : mayaBool μ i <;> cases hv : vacuumBool i <;> simp_all
  · have hb : mayaBool μ i = vacuumBool i := by
      by_contra hne
      exact hi ((mem_mayaDefectSites_iff_mayaBool_ne μ i).mpr hne)
    simp [flipVacuum, hi, hb]

/-- The ranked defect map is injective. -/
theorem rankedMayaDefects_injective : Function.Injective rankedMayaDefects := by
  intro Λ Θ h
  apply allMaya_injective
  change mayaBool Λ.2.1 = mayaBool Θ.2.1
  rw [mayaBool_eq_flipVacuum_mayaDefectSites,
    mayaBool_eq_flipVacuum_mayaDefectSites]
  change mayaDefectSites Λ.2.1 = mayaDefectSites Θ.2.1 at h
  exact congrArg flipVacuum h

/-- The actual paper-parameter Plancherel law on finite vacuum-defect sets. -/
noncomputable def paperPlancherelDefectPMF (t : ℝ≥0) : PMF (Finset ℤ) :=
  (poissonizedPlancherelPMF (t ^ 2)).map rankedMayaDefects

/-- Every defect atom has its BOO principal-minor mass. -/
theorem paperPlancherelDefectPMF_apply_image (t : ℝ≥0) (Λ : AllYoungDiagrams) :
    paperPlancherelDefectPMF t (rankedMayaDefects Λ) =
      ENNReal.ofReal (Real.exp (-(t : ℝ) ^ 2) * booLAtom t Λ) := by
  unfold paperPlancherelDefectPMF
  rw [map_apply_image_of_injective rankedMayaDefects rankedMayaDefects_injective]
  obtain ⟨n, μ⟩ := Λ
  rw [← poissonizedPlancherelMayaPMF_apply_image]
  exact poissonizedPlancherelMayaPMF_apply_image_eq_booL t n μ

/-- Boolean Maya configurations are the vacuum flip of the defect law. -/
theorem paperPlancherelMayaPMF_eq_map_flipVacuum (t : ℝ≥0) :
    paperPlancherelMayaPMF t = (paperPlancherelDefectPMF t).map flipVacuum := by
  unfold paperPlancherelMayaPMF poissonizedPlancherelMayaPMF paperPlancherelDefectPMF
  rw [PMF.map_comp]
  congr 1
  funext Λ
  exact mayaBool_eq_flipVacuum_mayaDefectSites Λ.2.1

/-- A finite Boolean window represented by its defects from the restricted
vacuum. -/
def localFlipVacuum (J : Finset ℤ) (S : Finset J) : J → Bool :=
  fun i => if i ∈ S then !(restrictBool J vacuumBool i) else restrictBool J vacuumBool i

lemma restrictBool_flipVacuum (J : Finset ℤ) (S : Finset ℤ) :
    restrictBool J (flipVacuum S) = localFlipVacuum J (restrictToWindow J S) := by
  funext i
  simp [restrictBool, flipVacuum, localFlipVacuum, restrictToWindow]

lemma localFlipVacuum_flipConfiguration (J : Finset ℤ) (S : Finset J) :
    localFlipVacuum J (flipConfiguration (vacuumWindow J) S) =
      configurationToLocalBool J S := by
  funext i
  by_cases hiS : i ∈ S
  · by_cases hi : i.1 < 0
    · have hiZ : i ∈ vacuumWindow J := by simp [vacuumWindow, hi]
      simp [configurationToLocalBool, localFlipVacuum, flipConfiguration,
        restrictBool, vacuumBool, hiS, hiZ, hi]
    · have hiZ : i ∉ vacuumWindow J := by simp [vacuumWindow, hi]
      simp [configurationToLocalBool, localFlipVacuum, flipConfiguration,
        restrictBool, vacuumBool, hiS, hiZ, hi]
  · by_cases hi : i.1 < 0
    · have hiZ : i ∈ vacuumWindow J := by simp [vacuumWindow, hi]
      simp [configurationToLocalBool, localFlipVacuum, flipConfiguration,
        restrictBool, vacuumBool, hiS, hiZ, hi]
    · have hiZ : i ∉ vacuumWindow J := by simp [vacuumWindow, hi]
      simp [configurationToLocalBool, localFlipVacuum, flipConfiguration,
        restrictBool, vacuumBool, hiS, hiZ, hi]

/-- The remaining countable generating-function input.  Every finite
restriction of the actual Plancherel defect law has the compressed signed BOO
correlation generating determinant. -/
def HasPaperBooDefectGenerating (t : ℝ≥0) : Prop :=
  ∀ J : Finset ℤ,
    HasProjectionGenerating ((paperPlancherelDefectPMF t).map (restrictToWindow J))
      (booCorrelationWindowKernel J (t : ℝ))

/-- Finite generating-determinant uniqueness identifies a defect window once
its generating function is known. -/
theorem paperPlancherelDefectWindow_eq_bessel (t : ℝ≥0)
    (h : HasPaperBooDefectGenerating t) (J : Finset ℤ) :
    (paperPlancherelDefectPMF t).map (restrictToWindow J) =
      besselDefectWindowPMF J (2 * (t : ℝ)) :=
  eq_of_hasProjectionGenerating (h J)
    (hasProjectionGenerating_besselDefect_booCorrelation J (t : ℝ))

/-- PMF-level Boolean window transport of the defect identification. -/
theorem paperPlancherelMayaWindow_eq_bessel_pmf (t : ℝ≥0)
    (h : HasPaperBooDefectGenerating t) (J : Finset ℤ) :
    (paperPlancherelMayaPMF t).map (restrictBool J) =
      (besselWindowPMF J (2 * (t : ℝ))).map (configurationToLocalBool J) := by
  have hd := paperPlancherelDefectWindow_eq_bessel t h J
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
    _ = (((paperPlancherelDefectPMF t).map (restrictToWindow J)).map
      (localFlipVacuum J)) := hleft.symm
    _ = (besselDefectWindowPMF J (2 * (t : ℝ))).map (localFlipVacuum J) :=
      congrArg (PMF.map (localFlipVacuum J)) hd
    _ = _ := hright

/-- **Conditional positive-`t` BOO identification.**  The sole input is the
explicit countable defect generating property above; no vacuum special case is
used as a substitute for it. -/
theorem hasPaperBesselFiniteDimensionalLaws_of_defectGenerating
    (t : ℝ≥0) (h : HasPaperBooDefectGenerating t) :
    HasPaperBesselFiniteDimensionalLaws t := by
  intro J
  rw [PMF.toMeasure_map _ _ (measurable_restrictBool J)]
  change ((paperPlancherelMayaPMF t).map (restrictBool J)).toMeasure =
    ((besselWindowPMF J (2 * (t : ℝ))).map (configurationToLocalBool J)).toMeasure
  rw [paperPlancherelMayaWindow_eq_bessel_pmf t h J]

/-- Consequently the same single input identifies the full laws by the
accepted projective-uniqueness theorem. -/
theorem paperPlancherelMaya_toMeasure_of_defectGenerating
    (t : ℝ≥0) (h : HasPaperBooDefectGenerating t) :
    (paperPlancherelMayaPMF t).toMeasure =
      (besselInfiniteVolumeMeasure (2 * (t : ℝ))).toMeasure :=
  paperPlancherelMaya_toMeasure_of_finiteDimensional t
    (hasPaperBesselFiniteDimensionalLaws_of_defectGenerating t h)

end LargestTypicalDegrees.PlancherelMaya
