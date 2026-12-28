import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Finite empirical probability laws

A finite nonempty sample is represented by the pushforward of the uniform PMF.
The formulas below are exact, including the normalization.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators

namespace LargestTypicalDegrees

/-- The empirical law of a finite nonempty family of points. -/
noncomputable def empiricalLaw
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] [Nonempty α] [MeasurableSpace Ω] (f : α → Ω) :
    ProbabilityMeasure Ω :=
  ⟨((PMF.uniformOfFintype α).map f).toMeasure, inferInstance⟩

@[simp] theorem empiricalLaw_toMeasure
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] [Nonempty α] [MeasurableSpace Ω] (f : α → Ω) :
    (empiricalLaw f : Measure Ω) = ((PMF.uniformOfFintype α).map f).toMeasure := rfl

/-- The exact empirical probability of a measurable event. -/
theorem empiricalLaw_apply
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] [Nonempty α] [MeasurableSpace Ω]
    (f : α → Ω) {s : Set Ω} (hs : MeasurableSet s) :
    (empiricalLaw f : Measure Ω) s =
      (Nat.card (f ⁻¹' s) : ℝ≥0∞) / (Nat.card α : ℝ≥0∞) := by
  classical
  rw [empiricalLaw_toMeasure, PMF.toMeasure_map_apply _ _ _ (measurable_of_finite f) hs]
  rw [PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_preimage (measurable_of_finite f) hs)]
  simp only [Nat.card_eq_fintype_card]

/-- Real-valued form of `empiricalLaw_apply`. -/
theorem empiricalLaw_real_apply
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] [Nonempty α] [MeasurableSpace Ω]
    (f : α → Ω) {s : Set Ω} (hs : MeasurableSet s) :
    (empiricalLaw f : Measure Ω).real s =
      (Nat.card (f ⁻¹' s) : ℝ) / (Nat.card α : ℝ) := by
  rw [measureReal_def, empiricalLaw_apply f hs, ENNReal.toReal_div]
  simp

/-- Integration against an empirical law is the ordinary sample average. -/
theorem integral_empiricalLaw
    {α Ω : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] [Nonempty α] [MeasurableSpace Ω]
    (f : α → Ω) {g : Ω → ℝ} (hg : StronglyMeasurable g) :
    (∫ ω, g ω ∂(empiricalLaw f : Measure Ω)) =
      (Nat.card α : ℝ)⁻¹ * ∑ a, g (f a) := by
  let p := PMF.uniformOfFintype α
  have hf : Measurable f := measurable_of_finite f
  change (∫ ω, g ω ∂((p.map f).toMeasure)) = _
  rw [← PMF.toMeasure_map f p hf, integral_map_of_stronglyMeasurable hf hg,
    PMF.integral_eq_sum]
  simp only [p, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [Finset.mul_sum]

end LargestTypicalDegrees
