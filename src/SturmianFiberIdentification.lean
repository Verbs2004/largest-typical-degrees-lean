import SturmianCharacterization
import ArcsineIrrational

/-!
# Almost-everywhere identification of Sturmian fibers

Countable intersection of the fixed-window events, followed by the accepted
uniqueness theorem for irrational-density mechanical Sturmian laws.
-/

noncomputable section

open Set Function Filter MeasureTheory MeasureTheory.Measure Finset
open scoped Pointwise Topology ENNReal BigOperators

namespace LargestTypicalDegrees

/-- Fiberwise shift invariance and two-value interval events identify almost
every fiber with the canonical Sturmian law.  No measurability of the fiber
kernel is needed for this almost-everywhere statement. -/
theorem ae_eq_sturmLaw_of_fiber_twoValueEvents {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : α → ℝ) (σ : α → Measure (ℤ → ℤ))
    [∀ x, IsProbabilityMeasure (σ x)]
    (hp : ∀ᵐ x ∂μ, Irrational (p x))
    (hshift : ∀ᵐ x ∂μ, MeasurePreserving configurationShift (σ x) (σ x))
    (htwo : ∀ (r : ℤ) (h : ℕ), 0 < h →
      ∀ᵐ x ∂μ, σ x (twoValueEvent (p x) r h) = 1) :
    ∀ᵐ x ∂μ, σ x = sturmLaw (p x) := by
  have htwo' : ∀ᵐ x ∂μ, ∀ (r : ℤ) (h : ℕ), 0 < h →
      σ x (twoValueEvent (p x) r h) = 1 := by
    rw [ae_all_iff]
    intro r
    rw [ae_all_iff]
    intro h
    by_cases hh : 0 < h
    · filter_upwards [htwo r h hh] with x hx
      exact fun _ => hx
    · filter_upwards [] with x
      exact fun hpos => (hh hpos).elim
  filter_upwards [hp, hshift, htwo'] with x hpx hshiftx htwox
  exact eq_sturmLaw_of_twoValueEvents hpx hshiftx htwox

/-- Arcsine-specialized fiber identification in the open bulk.  The
irrationality hypothesis is discharged by strict monotonicity of the arcsine
profile, leaving exactly shift invariance and the fixed-window events. -/
theorem ae_eq_sturmLaw_arcsineDensity_of_fiber_twoValueEvents
    (σ : ℝ → Measure (ℤ → ℤ)) [∀ x, IsProbabilityMeasure (σ x)]
    (hshift : ∀ᵐ x ∂(volume.restrict (Set.Ioo (-2) 2)),
      MeasurePreserving configurationShift (σ x) (σ x))
    (htwo : ∀ (r : ℤ) (h : ℕ), 0 < h →
      ∀ᵐ x ∂(volume.restrict (Set.Ioo (-2) 2)),
        σ x (twoValueEvent (arcsineDensity x) r h) = 1) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (-2) 2)),
      σ x = sturmLaw (arcsineDensity x) := by
  exact ae_eq_sturmLaw_of_fiber_twoValueEvents
    (volume.restrict (Set.Ioo (-2) 2)) arcsineDensity σ
    ae_irrational_arcsineDensity_restrict hshift htwo

end LargestTypicalDegrees
