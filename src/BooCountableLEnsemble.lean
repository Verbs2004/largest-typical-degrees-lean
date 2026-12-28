import BooDefectClassification
import BooLPartitionFunction

/-!
# The countable BOO `L`-ensemble

Maya-defect classification reindexes all nonzero BOO principal minors by ranked
Young diagrams.  This gives the global partition function and a normalized PMF
on finite integer subsets.  That PMF is exactly the defect pushforward of
Poissonized Plancherel measure.
-/

noncomputable section

open scoped BigOperators Matrix ENNReal Topology Nat NNReal
open Finset Filter MeasureTheory

namespace LargestTypicalDegrees

open Concentration PlancherelMaya

/-- Unnormalized global BOO site weight. -/
noncomputable def booGlobalMinorWeight (t : ℝ≥0) (S : Finset ℤ) : ℝ :=
  principalMinor (booLSiteMatrix (t : ℝ)) S

lemma booGlobalMinorWeight_nonneg (t : ℝ≥0) (S : Finset ℤ) :
    0 ≤ booGlobalMinorWeight t S := principalMinor_booLSite_nonneg _ _

lemma booGlobalMinorWeight_eq_zero_of_notMem_range (t : ℝ≥0) (S : Finset ℤ)
    (hS : S ∉ Set.range allMayaDefectSites) : booGlobalMinorWeight t S = 0 := by
  by_contra hne
  obtain ⟨μ, hμ⟩ := exists_mayaDefectSites_of_principalMinor_ne_zero (t : ℝ) S hne
  apply hS
  refine ⟨⟨μ.card, ⟨μ, rfl⟩⟩, ?_⟩
  exact hμ

/-- All nonzero BOO site weights are supported on the ranked-defect image. -/
theorem hasSum_booGlobalMinorWeight (t : ℝ≥0) :
    HasSum (booGlobalMinorWeight t) (Real.exp ((t : ℝ) ^ 2)) := by
  apply (allMayaDefectSites_injective.hasSum_iff
    (f := booGlobalMinorWeight t) (fun S hS =>
      booGlobalMinorWeight_eq_zero_of_notMem_range t S hS)).mp
  exact hasSum_booLAtom t

/-- Normalized global BOO configuration weight. -/
noncomputable def booGlobalRealWeight (t : ℝ≥0) (S : Finset ℤ) : ℝ :=
  Real.exp (-(t : ℝ) ^ 2) * booGlobalMinorWeight t S

lemma booGlobalRealWeight_nonneg (t : ℝ≥0) (S : Finset ℤ) :
    0 ≤ booGlobalRealWeight t S :=
  mul_nonneg (Real.exp_nonneg _) (booGlobalMinorWeight_nonneg t S)

/-- Normalization of the global BOO weight series. -/
theorem hasSum_booGlobalRealWeight (t : ℝ≥0) :
    HasSum (booGlobalRealWeight t) 1 := by
  have h := (hasSum_booGlobalMinorWeight t).mul_left (Real.exp (-(t : ℝ) ^ 2))
  have hprod : Real.exp (-(t : ℝ) ^ 2) * Real.exp ((t : ℝ) ^ 2) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [hprod] at h
  exact h

lemma summable_booGlobalRealWeight (t : ℝ≥0) : Summable (booGlobalRealWeight t) :=
  (hasSum_booGlobalRealWeight t).summable

/-- The normalized countable BOO `L`-ensemble on all finite integer subsets. -/
noncomputable def booCountableLEnsemble (t : ℝ≥0) : PMF (Finset ℤ) :=
  ⟨fun S => ENNReal.ofReal (booGlobalRealWeight t S), by
    have hs : (∑' S : Finset ℤ, ENNReal.ofReal (booGlobalRealWeight t S)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (booGlobalRealWeight_nonneg t)
        (summable_booGlobalRealWeight t), (hasSum_booGlobalRealWeight t).tsum_eq,
        ENNReal.ofReal_one]
    rw [← hs]
    exact ENNReal.summable.hasSum⟩

@[simp] theorem booCountableLEnsemble_apply (t : ℝ≥0) (S : Finset ℤ) :
    booCountableLEnsemble t S = ENNReal.ofReal (booGlobalRealWeight t S) := rfl

/-- The actual Plancherel law pushed forward to Maya defect subsets. -/
noncomputable def paperBooDefectPMF (t : ℝ≥0) : PMF (Finset ℤ) :=
  (poissonizedPlancherelPMF (t ^ 2)).map allMayaDefectSites

/-- **The global BOO `L`-ensemble is the Plancherel defect law.** -/
theorem paperBooDefectPMF_eq_booCountableLEnsemble (t : ℝ≥0) :
    paperBooDefectPMF t = booCountableLEnsemble t := by
  apply PMF.ext
  intro S
  by_cases hS : S ∈ Set.range allMayaDefectSites
  · obtain ⟨Λ, rfl⟩ := hS
    rw [paperBooDefectPMF, map_apply_image_of_injective allMayaDefectSites
      allMayaDefectSites_injective]
    change poissonizedPlancherelPMF (t ^ 2) Λ = ENNReal.ofReal
      (Real.exp (-(t : ℝ) ^ 2) *
        principalMinor (booLSiteMatrix (t : ℝ)) (mayaDefectSites Λ.2.1))
    rw [← poissonizedPlancherelMayaPMF_apply_image,
      poissonizedPlancherelMayaPMF_apply_image_eq_booL]
  · have hzero := booGlobalMinorWeight_eq_zero_of_notMem_range t S hS
    change (paperBooDefectPMF t) S = ENNReal.ofReal (booGlobalRealWeight t S)
    rw [booGlobalRealWeight, hzero, mul_zero, ENNReal.ofReal_zero]
    unfold paperBooDefectPMF
    rw [PMF.map_apply]
    calc
      _ = ∑' _ : AllYoungDiagrams, (0 : ℝ≥0∞) := by
        apply tsum_congr
        intro Λ
        have hne : S ≠ allMayaDefectSites Λ := by
          intro h
          apply hS
          exact ⟨Λ, h.symm⟩
        exact if_neg hne
      _ = 0 := tsum_zero

end LargestTypicalDegrees
