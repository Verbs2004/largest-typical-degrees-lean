import CentralEmpiricalShift

/-!
# Exact events for concrete empirical laws
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise Real Nat BoundedContinuousFunction

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

/-- Every empirical event probability is the normalized number of sample
points in the event. -/
theorem centralEmpiricalLaw_real_apply {C : ℝ} [Fact (0 < C)]
    (η : ℤ → ℤ) (R : ℕ) (t : ℝ) (hR : 0 < R)
    (E : Set (LocalPosition C × BinaryConfiguration)) (hE : MeasurableSet E) :
    (centralEmpiricalLaw C η R t hR : Measure (LocalPosition C × BinaryConfiguration)).real E =
      ((2 * R : ℝ)⁻¹) * ∑ a ∈ centralSample R,
        if centralObservation C t η a ∈ E then (1 : ℝ) else 0 := by
  have hmeas : StronglyMeasurable (E.indicator (1 : (LocalPosition C × BinaryConfiguration) → ℝ)) :=
    (measurable_const.indicator hE).stronglyMeasurable
  rw [← integral_indicator_one hE, integral_centralEmpiricalLaw _ _ _ _ hmeas]
  apply congrArg (fun X : ℝ => ((2 * (R : ℝ))⁻¹) * X)
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : centralObservation C t η a ∈ E <;> simp [Set.indicator, h]

lemma centralObservation_mem_binaryHookEvent {C : ℝ} [Fact (0 < C)]
    {t : ℝ} {η : ℤ → ℤ} (hη : ∀ j, η j = 0 ∨ η j = 1) (a : ℤ) (k : ℕ) :
    centralObservation C t η a ∈ Set.univ ×ˢ binaryHookEvent k ↔
      translateConfiguration a η ∈ hookEvent k := by
  simp only [centralObservation, Set.mem_prod, Set.mem_univ, true_and]
  change binaryToEta (binaryTranslate a (etaToBinary η)) ∈ hookEvent k ↔ _
  rw [binaryToEta_translate, binaryToEta_etaToBinary_of_binary hη]

/-- Exact translated-hookEvent sum for a binary configuration. -/
theorem centralEmpiricalLaw_real_binaryHookEvent {C : ℝ} [Fact (0 < C)]
    {η : ℤ → ℤ} (hη : ∀ j, η j = 0 ∨ η j = 1)
    (R : ℕ) (t : ℝ) (hR : 0 < R) (k : ℕ) :
    (centralEmpiricalLaw C η R t hR : Measure (LocalPosition C × BinaryConfiguration)).real (Set.univ ×ˢ binaryHookEvent k) =
      ((2 * R : ℝ)⁻¹) * ∑ a ∈ centralSample R,
        if translateConfiguration a η ∈ hookEvent k then (1 : ℝ) else 0 := by
  rw [centralEmpiricalLaw_real_apply _ _ _ _ _
    (MeasurableSet.univ.prod (measurableSet_binaryHookEvent k))]
  apply congrArg (fun X : ℝ => ((2 * (R : ℝ))⁻¹) * X)
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : translateConfiguration a η ∈ hookEvent k
  · rw [if_pos h, if_pos ((centralObservation_mem_binaryHookEvent hη a k).mpr h)]
  · rw [if_neg h, if_neg (fun hmem => h ((centralObservation_mem_binaryHookEvent hη a k).mp hmem))]

lemma centralObservation_mem_badWindow {C : ℝ} [Fact (0 < C)]
    {t : ℝ} {η : ℤ → ℤ} (hη : ∀ j, η j = 0 ∨ η j = 1)
    {a : ℤ} (ha : |(a : ℝ) / t| ≤ C) (r : ℤ) (h : ℕ) (κ δ : ℝ) (hδ : 0 < δ) :
    centralObservation C t η a ∈ binaryBadWindowSet C arcsineDensity r h κ δ ↔
      |(a : ℝ) / t| < 2 - κ ∧
      δ < integerDist ((h : ℝ) * arcsineDensity ((a : ℝ) / t)) ∧
      translateConfiguration a η ∉ twoValueEvent (arcsineDensity ((a : ℝ) / t)) r h := by
  rw [centralObservation_of_mem ha, mem_binaryBadWindowSet_iff r h κ δ hδ]
  simp only [binaryToEta_translate, binaryToEta_etaToBinary_of_binary hη]

end LargestTypicalDegrees


namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

/-- Exact normalized count in the open bad-window event. -/
theorem centralEmpiricalLaw_real_badWindow {C : ℝ} [Fact (0 < C)]
    {η : ℤ → ℤ} (hη : ∀ j, η j = 0 ∨ η j = 1)
    (R : ℕ) (t : ℝ) (hR : 0 < R)
    (hpos : ∀ a ∈ centralSample R, |(a : ℝ) / t| ≤ C)
    (r : ℤ) (h : ℕ) (κ δ : ℝ) (hδ : 0 < δ) :
    (centralEmpiricalLaw C η R t hR : Measure (LocalPosition C × BinaryConfiguration)).real
      (binaryBadWindowSet C arcsineDensity r h κ δ) =
      ((2 * R : ℝ)⁻¹) * ∑ a ∈ centralSample R,
        if |(a : ℝ) / t| < 2 - κ ∧
          δ < integerDist ((h : ℝ) * arcsineDensity ((a : ℝ) / t)) ∧
          translateConfiguration a η ∉ twoValueEvent (arcsineDensity ((a : ℝ) / t)) r h
        then (1 : ℝ) else 0 := by
  rw [centralEmpiricalLaw_real_apply _ _ _ _ _
    (isOpen_binaryBadWindowSet continuous_arcsineDensity r h κ δ).measurableSet]
  apply congrArg (fun X : ℝ => ((2 * (R : ℝ))⁻¹) * X)
  apply Finset.sum_congr rfl
  intro a ha
  rw [centralObservation_mem_badWindow hη (hpos a ha) r h κ δ hδ]
  by_cases hbad : |(a : ℝ) / t| < 2 - κ ∧
    δ < integerDist ((h : ℝ) * arcsineDensity ((a : ℝ) / t)) ∧
    translateConfiguration a η ∉ twoValueEvent (arcsineDensity ((a : ℝ) / t)) r h <;>
    simp [hbad]

/-- Convergence of real event probabilities to zero implies the same
convergence for the underlying `ENNReal` measures. -/
theorem tendsto_measure_of_tendsto_real
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω) [∀ n, IsFiniteMeasure (μ n)]
    (E : Set Ω) (h : Tendsto (fun n => (μ n).real E) atTop (𝓝 0)) :
    Tendsto (fun n => μ n E) atTop (𝓝 0) := by
  have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp h
  simp only [Function.comp_def, measureReal_def] at h0 ⊢
  convert h0 using 1
  · funext n
    exact (ENNReal.ofReal_toReal (measure_ne_top (μ n) E)).symm
  · simp

end LargestTypicalDegrees
