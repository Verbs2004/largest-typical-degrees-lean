import ArcsineProfile
import SturmianCharacterization

/-!
# Irrationality of the arcsine density almost everywhere in the bulk
-/

noncomputable section

open Set Function Filter MeasureTheory MeasureTheory.Measure
open scoped Pointwise Topology ENNReal BigOperators Real Nat

namespace LargestTypicalDegrees

/-- An injective real function takes rational values on a set only at countably
many points of that set. -/
theorem countable_not_irrational_of_injOn {f : ℝ → ℝ} {s : Set ℝ}
    (hf : Set.InjOn f s) :
    {x | x ∈ s ∧ ¬Irrational (f x)}.Countable := by
  let bad := {x | x ∈ s ∧ ¬Irrational (f x)}
  have hinj : Set.InjOn f bad := hf.mono (fun x hx => hx.1)
  apply Set.countable_of_injective_of_countable_image hinj
  have himg : f '' bad ⊆ Set.range Rat.cast := by
    rintro y ⟨x, hx, rfl⟩
    have hxrat : f x ∈ Set.range Rat.cast := by
      simpa only [Irrational, not_not] using hx.2
    exact hxrat
  exact (Set.countable_range Rat.cast).mono himg

/-- The extended arcsine density is strictly decreasing on the open bulk. -/
theorem strictAntiOn_arcsineDensity : StrictAntiOn arcsineDensity (Set.Ioo (-2) 2) := by
  intro x hx y hy hxy
  rw [arcsineDensity_of_mem_Ioo hx, arcsineDensity_of_mem_Ioo hy]
  apply (div_lt_div_iff_of_pos_right Real.pi_pos).mpr
  apply Real.strictAntiOn_arccos
  · constructor <;> linarith [hx.1, hx.2]
  · constructor <;> linarith [hy.1, hy.2]
  · linarith

/-- Rational values of the arcsine density occur only at countably many bulk
positions. -/
theorem countable_not_irrational_arcsineDensity :
    {x | x ∈ Set.Ioo (-2) 2 ∧ ¬Irrational (arcsineDensity x)}.Countable :=
  countable_not_irrational_of_injOn strictAntiOn_arcsineDensity.injOn

/-- Almost every real position in the open bulk has irrational arcsine
density. -/
theorem ae_irrational_arcsineDensity_on_Ioo :
    ∀ᵐ x : ℝ ∂volume, x ∈ Set.Ioo (-2) 2 → Irrational (arcsineDensity x) := by
  have hnull : volume {x | x ∈ Set.Ioo (-2) 2 ∧ ¬Irrational (arcsineDensity x)} = 0 :=
    countable_not_irrational_arcsineDensity.measure_zero volume
  have hae : ∀ᵐ x : ℝ ∂volume,
      x ∉ {x | x ∈ Set.Ioo (-2) 2 ∧ ¬Irrational (arcsineDensity x)} := by
    rw [ae_iff]
    simpa [and_assoc] using hnull
  filter_upwards [hae] with x hx
  intro hxs
  by_contra hn
  exact hx ⟨hxs, hn⟩

/-- Restricted-measure form used by fiberwise Sturmian identification. -/
theorem ae_irrational_arcsineDensity_restrict :
    ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioo (-2) 2)), Irrational (arcsineDensity x) :=
  (ae_restrict_iff' measurableSet_Ioo).mpr ae_irrational_arcsineDensity_on_Ioo

end LargestTypicalDegrees
