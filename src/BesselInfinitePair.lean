/-
Two-site cylinder probabilities for the actual infinite-volume Bessel law.
-/
import PaperBesselFiniteDimensionalLaws
import PairMinor
import BesselCharge

open scoped BigOperators Matrix ENNReal Topology Nat NNReal Classical
open Finset Filter MeasureTheory Set

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees Concentration

noncomputable section

/-- Joint particle probability at two distinct sites of the infinite Bessel
configuration. -/
theorem besselInfinite_pair (x : ℝ) {i j : ℤ} (hij : i ≠ j) :
    (besselInfiniteVolumeMeasure x).toMeasure.real
      {η | η i = true ∧ η j = true} =
    besselProjectionX i i x * besselProjectionX j j x -
      besselProjectionX i j x * besselProjectionX j i x := by
  let J : Finset ℤ := {i, j}
  let i' : J := ⟨i, by simp [J]⟩
  let j' : J := ⟨j, by simp [J]⟩
  have hij' : i' ≠ j' := by
    intro h
    apply hij
    exact congrArg Subtype.val h
  have hmap := isProjectiveLimit_besselInfiniteVolumeMeasure x J
  change Measure.map (restrictBool J) (besselInfiniteVolumeMeasure x).toMeasure =
    besselFiniteDimensionalLaws x J at hmap
  calc
    (besselInfiniteVolumeMeasure x).toMeasure.real
        {η | η i = true ∧ η j = true} =
        ((besselInfiniteVolumeMeasure x).toMeasure.map (restrictBool J)).real
          {f | f i' = true ∧ f j' = true} := by
      simp only [measureReal_def]
      rw [Measure.map_apply (measurable_restrictBool J) (Set.toFinite _).measurableSet]
      rfl
    _ = (besselFiniteDimensionalLaws x J).real
          {f | f i' = true ∧ f j' = true} := by rw [hmap]
    _ = besselProjectionX i i x * besselProjectionX j j x -
          besselProjectionX i j x * besselProjectionX j i x := by
      unfold besselFiniteDimensionalLaws besselLocalBooleanWindowMeasure
      change (((besselWindowPMF J x).map (configurationToLocalBool J)).toMeasure.real
        {f | f i' = true ∧ f j' = true}) = _
      rw [measureReal_def, PMF.toMeasure_map_apply _ _ _
        (measurable_configurationToLocalBool J) (Set.toFinite _).measurableSet]
      have hE : configurationToLocalBool J ⁻¹' {f | f i' = true ∧ f j' = true} =
          {S : Finset J | {i', j'} ⊆ S} := by
        ext S
        simp [configurationToLocalBool, Finset.insert_subset_iff,
          Finset.singleton_subset_iff]
      rw [hE]
      change (besselWindowPMF J x).toMeasure.real {S : Finset J | {i', j'} ⊆ S} = _
      rw [pmfMeasureReal_required_besselWindow, principalMinor_pair _ hij']
      rfl

/-- The particle--hole probability at an ordered pair of distinct sites. -/
theorem besselInfinite_particleHole (x : ℝ) {i j : ℤ} (hij : i ≠ j) :
    (besselInfiniteVolumeMeasure x).toMeasure.real
      {η | η i = true ∧ η j = false} =
    besselProjectionX i i x * (1 - besselProjectionX j j x) +
      besselProjectionX i j x ^ 2 := by
  have hset : {η : ℤ → Bool | η i = true ∧ η j = false} =
      {η | η i = true} \ {η | η i = true ∧ η j = true} := by
    ext η
    by_cases hi : η i = true <;> by_cases hj : η j = true <;> simp [hi, hj]
  have hsub : {η : ℤ → Bool | η i = true ∧ η j = true} ⊆ {η | η i = true} := by
    intro η hη
    exact hη.1
  rw [hset, measureReal_diff hsub (by measurability),
    besselInfinite_particle, besselInfinite_pair x hij]
  have hcomm := besselProjectionX_comm' i j x
  rw [← hcomm]
  ring

end

end LargestTypicalDegrees.PlancherelMaya
