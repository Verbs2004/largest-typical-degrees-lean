import CentralEmpiricalEvents

/-!
# Direct central translated-hookEvent limit
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise Real Nat BoundedContinuousFunction

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

/-- Direct normalized translated-hookEvent limit for concrete empirical laws.
The shift estimate is proved.  The remaining inputs are the position marginal
and the three real bad-fraction estimates. -/
theorem tendsto_centralEmpiricalLaw_binaryHookEvent
    {C : ℝ} [Fact (0 < C)] (η : ℕ → ℤ → ℤ)
    (hη : ∀ n j, η n j = 0 ∨ η n j = 1)
    (R : ℕ → ℕ) (t : ℕ → ℝ)
    (hR : ∀ n, 0 < R n) (hRtop : Tendsto R atTop atTop)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0))
    (hsupport : ∀ n a, a ∈ Finset.Icc (-(R n : ℤ)) (R n : ℤ) →
      |(a : ℝ) / t n| ≤ C)
    (hpos : Tendsto (positionLaw ∘ fun n => centralEmpiricalLaw C (η n) (R n) (t n) (hR n))
      atTop (𝓝 (localUniformLaw C)))
    (hbad : ∀ (r : ℤ) (h : ℕ), 0 < h → ∀ (κ δ : ℚ), 0 < κ → 0 < δ →
      Tendsto (fun n => (centralEmpiricalLaw C (η n) (R n) (t n) (hR n) :
        Measure (LocalPosition C × BinaryConfiguration)).real
        (binaryBadWindowSet C arcsineDensity r h (κ : ℝ) (δ : ℝ))) atTop (𝓝 0))
    (hright : ∀ (r : ℤ) (κ : ℚ), 0 < κ → Tendsto (fun n =>
      (centralEmpiricalLaw C (η n) (R n) (t n) (hR n) :
        Measure (LocalPosition C × BinaryConfiguration)).real
        (binaryRightVacuumBadSet C r (κ : ℝ))) atTop (𝓝 0))
    (hleft : ∀ (r : ℤ) (κ : ℚ), 0 < κ → Tendsto (fun n =>
      (centralEmpiricalLaw C (η n) (R n) (t n) (hR n) :
        Measure (LocalPosition C × BinaryConfiguration)).real
        (binaryLeftVacuumBadSet C r (κ : ℝ))) atTop (𝓝 0))
    (k : ℕ) :
    Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * ∑ a ∈ centralSample (R n),
      if translateConfiguration a (η n) ∈ hookEvent k then (1 : ℝ) else 0)
      atTop (𝓝 (centralHookLimit C k)) := by
  have hshift : ∀ g : (LocalPosition C × BinaryConfiguration) →ᵇ ℝ,
      Tendsto (fun n =>
        (∫ z, g z ∂(localShiftLaw (centralEmpiricalLaw C (η n) (R n) (t n) (hR n)) : Measure _)) -
        ∫ z, g z ∂(centralEmpiricalLaw C (η n) (R n) (t n) (hR n) : Measure _))
        atTop (𝓝 0) := by
    intro g
    exact tendsto_centralEmpiricalLaw_integral_shift_sub η R t hR hRtop ht ht0 hsupport g
  have hbad' : ∀ (r : ℤ) (h : ℕ), 0 < h → ∀ (κ δ : ℚ), 0 < κ → 0 < δ →
      Tendsto (fun n => (centralEmpiricalLaw C (η n) (R n) (t n) (hR n) :
        Measure (LocalPosition C × BinaryConfiguration))
        (binaryBadWindowSet C arcsineDensity r h (κ : ℝ) (δ : ℝ))) atTop (𝓝 0) := by
    intro r h hh κ δ hκ hδ
    exact tendsto_measure_of_tendsto_real _ _ (hbad r h hh κ δ hκ hδ)
  have hright' : ∀ (r : ℤ) (κ : ℚ), 0 < κ → Tendsto (fun n =>
      (centralEmpiricalLaw C (η n) (R n) (t n) (hR n) :
        Measure (LocalPosition C × BinaryConfiguration))
        (binaryRightVacuumBadSet C r (κ : ℝ))) atTop (𝓝 0) := by
    intro r κ hκ
    exact tendsto_measure_of_tendsto_real _ _ (hright r κ hκ)
  have hleft' : ∀ (r : ℤ) (κ : ℚ), 0 < κ → Tendsto (fun n =>
      (centralEmpiricalLaw C (η n) (R n) (t n) (hR n) :
        Measure (LocalPosition C × BinaryConfiguration))
        (binaryLeftVacuumBadSet C r (κ : ℝ))) atTop (𝓝 0) := by
    intro r κ hκ
    exact tendsto_measure_of_tendsto_real _ _ (hleft r κ hκ)
  have hmain := tendsto_empirical_binaryHookEvent
    (fun n => centralEmpiricalLaw C (η n) (R n) (t n) (hR n))
    hpos hshift hbad' hright' hleft' k
  simpa only [centralEmpiricalLaw_real_binaryHookEvent (hη _)] using hmain

/-- The same direct limit with the normalized real-interval integral as its
explicit target. -/
theorem tendsto_centralEmpiricalLaw_binaryHookEvent_setIntegral
    {C : ℝ} [Fact (0 < C)] (η : ℕ → ℤ → ℤ)
    (hη : ∀ n j, η n j = 0 ∨ η n j = 1)
    (R : ℕ → ℕ) (t : ℕ → ℝ)
    (hR : ∀ n, 0 < R n) (hRtop : Tendsto R atTop atTop)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0))
    (hsupport : ∀ n a, a ∈ Finset.Icc (-(R n : ℤ)) (R n : ℤ) →
      |(a : ℝ) / t n| ≤ C)
    (hpos : Tendsto (positionLaw ∘ fun n => centralEmpiricalLaw C (η n) (R n) (t n) (hR n))
      atTop (𝓝 (localUniformLaw C)))
    (hbad : ∀ (r : ℤ) (h : ℕ), 0 < h → ∀ (κ δ : ℚ), 0 < κ → 0 < δ →
      Tendsto (fun n => (centralEmpiricalLaw C (η n) (R n) (t n) (hR n) :
        Measure (LocalPosition C × BinaryConfiguration)).real
        (binaryBadWindowSet C arcsineDensity r h (κ : ℝ) (δ : ℝ))) atTop (𝓝 0))
    (hright : ∀ (r : ℤ) (κ : ℚ), 0 < κ → Tendsto (fun n =>
      (centralEmpiricalLaw C (η n) (R n) (t n) (hR n) :
        Measure (LocalPosition C × BinaryConfiguration)).real
        (binaryRightVacuumBadSet C r (κ : ℝ))) atTop (𝓝 0))
    (hleft : ∀ (r : ℤ) (κ : ℚ), 0 < κ → Tendsto (fun n =>
      (centralEmpiricalLaw C (η n) (R n) (t n) (hR n) :
        Measure (LocalPosition C × BinaryConfiguration)).real
        (binaryLeftVacuumBadSet C r (κ : ℝ))) atTop (𝓝 0))
    (k : ℕ) :
    Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * ∑ a ∈ centralSample (R n),
      if translateConfiguration a (η n) ∈ hookEvent k then (1 : ℝ) else 0)
      atTop (𝓝 (((2 * C : ℝ)⁻¹) * ∫ x in Set.Icc (-C) C,
        sturmHookDensity (arcsineDensity x) k)) := by
  rw [← centralHookLimit_eq_normalized_setIntegral k]
  exact tendsto_centralEmpiricalLaw_binaryHookEvent η hη R t hR hRtop ht ht0
    hsupport hpos hbad hright hleft k

end LargestTypicalDegrees
