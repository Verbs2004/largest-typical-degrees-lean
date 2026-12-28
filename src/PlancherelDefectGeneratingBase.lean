/-
Normalization and vacuum base cases for the BOO defect generating property.

The empty-window normalization is valid at every parameter.  The full vacuum
case is stated separately and is never used as evidence for positive `t`.
-/
import PlancherelDefectGeneratingSeries

noncomputable section

open scoped BigOperators Matrix ENNReal Nat NNReal Classical
open Finset MeasureTheory Filter Set

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees Concentration

/-- The countable BOO generating identity at the empty window is exactly the
accepted partition-function normalization, for every parameter. -/
theorem hasPaperBooAtomSeries_empty (t : ℝ≥0) (z : (∅ : Finset ℤ) → ℝ) :
    Real.exp (-(t : ℝ) ^ 2) *
      (∑' Λ : AllYoungDiagrams, booLAtom t Λ *
        ∏ i ∈ restrictToWindow (∅ : Finset ℤ) (rankedMayaDefects Λ), z i) =
      (realProjectionTilt (booCorrelationWindowKernel (∅ : Finset ℤ) (t : ℝ)) z).det := by
  have hnorm := tsum_booLAtom t
  have hempty (Λ : AllYoungDiagrams) :
      restrictToWindow (∅ : Finset ℤ) (rankedMayaDefects Λ) = ∅ := by
    ext i
    exact (Finset.notMem_empty i.1 i.2).elim
  simp_rw [hempty, Finset.prod_empty, mul_one, hnorm]
  rw [← Real.exp_add]
  simp [booCorrelationWindowKernel, booCorrelationSiteMatrix, realProjectionTilt]

/-- The vacuum flip map is injective. -/
lemma flipVacuum_injective : Function.Injective flipVacuum := by
  intro S T h
  ext i
  have hi := congrFun h i
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
    simp [flipVacuum, hiS, hiT] at hi ⊢

/-- PMF pushforward along an injective map is injective on laws. -/
lemma pmf_map_injective_of_injective {α β : Type*} (f : α → β)
    (hf : Function.Injective f) : Function.Injective (fun p : PMF α => p.map f) := by
  intro p q hpq
  apply PMF.ext
  intro a
  have ha := congrArg (fun r : PMF β => r (f a)) hpq
  rwa [map_apply_image_of_injective f hf, map_apply_image_of_injective f hf] at ha

/-- At zero rate the defect law is the point mass at the empty set. -/
theorem paperPlancherelDefectPMF_zero :
    paperPlancherelDefectPMF 0 = PMF.pure ∅ := by
  have h := paperPlancherelMayaPMF_eq_map_flipVacuum 0
  rw [paperPlancherelMayaPMF] at h
  norm_num only [pow_two, zero_mul] at h
  rw [poissonizedPlancherelMayaPMF_zero] at h
  have hpure : (PMF.pure (∅ : Finset ℤ)).map flipVacuum = PMF.pure vacuumBool := by
    rw [PMF.pure_map]
    rfl
  apply pmf_map_injective_of_injective flipVacuum flipVacuum_injective
  change (paperPlancherelDefectPMF 0).map flipVacuum = (PMF.pure ∅).map flipVacuum
  rw [hpure]
  exact h.symm

/-- **Vacuum base case only.**  The zero-parameter defect generating property
holds because both the law and the signed BOO kernel collapse to zero. -/
theorem hasPaperBooDefectGenerating_zero : HasPaperBooDefectGenerating 0 := by
  intro J z
  rw [paperPlancherelDefectPMF_zero, PMF.pure_map]
  have hflip : restrictToWindow J (∅ : Finset ℤ) = ∅ := by
    ext i
    simp [restrictToWindow]
  rw [hflip, configurationGenerating_pure]
  have hK : booCorrelationWindowKernel J ((0 : ℝ≥0) : ℝ) = 0 := by
    ext i j
    change booCorrelationSite 0 i.1 j.1 = 0
    exact booCorrelationSite_zero i.1 j.1
  rw [hK]
  simp [realProjectionTilt]

end LargestTypicalDegrees.PlancherelMaya
