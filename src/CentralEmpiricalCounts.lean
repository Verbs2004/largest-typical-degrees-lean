import CentralEmpiricalMain
import GlobalDiscrepancy

/-!
# Combinatorial bad-fraction inputs for the central limit
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise Real Nat BoundedContinuousFunction

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

lemma centralObservation_mem_rightVacuum_bad {C : ℝ} [Fact (0 < C)]
    {t : ℝ} {η : ℤ → ℤ} (hη : ∀ j, η j = 0 ∨ η j = 1)
    {a : ℤ} (ha : |(a : ℝ) / t| ≤ C) (r : ℤ) (κ : ℝ) :
    centralObservation C t η a ∈ binaryRightVacuumBadSet C r κ ↔
      2 + κ < (a : ℝ) / t ∧ η (a + r) = 1 := by
  rw [centralObservation_of_mem ha]
  simp only [binaryRightVacuumBadSet, Set.mem_setOf_eq, binaryTranslate]
  by_cases hz : η (a + r) = 0
  · simp [etaToBinary, hz]
  · have hz1 : η (a + r) = 1 := (hη _).resolve_left hz
    simp [etaToBinary, hz, hz1]

lemma centralObservation_mem_leftVacuum_bad {C : ℝ} [Fact (0 < C)]
    {t : ℝ} {η : ℤ → ℤ} (hη : ∀ j, η j = 0 ∨ η j = 1)
    {a : ℤ} (ha : |(a : ℝ) / t| ≤ C) (r : ℤ) (κ : ℝ) :
    centralObservation C t η a ∈ binaryLeftVacuumBadSet C r κ ↔
      (a : ℝ) / t < -2 - κ ∧ η (a + r) = 0 := by
  rw [centralObservation_of_mem ha]
  simp only [binaryLeftVacuumBadSet, Set.mem_setOf_eq, binaryTranslate]
  by_cases hz : η (a + r) = 0
  · simp [etaToBinary, hz]
  · have hz1 : η (a + r) = 1 := (hη _).resolve_left hz
    simp [etaToBinary, hz, hz1]

/-- Exact right exterior-defect count. -/
theorem centralEmpiricalLaw_real_rightVacuum {C : ℝ} [Fact (0 < C)]
    {η : ℤ → ℤ} (hη : ∀ j, η j = 0 ∨ η j = 1)
    (R : ℕ) (t : ℝ) (hR : 0 < R)
    (hpos : ∀ a ∈ centralSample R, |(a : ℝ) / t| ≤ C)
    (r : ℤ) (κ : ℝ) :
    (centralEmpiricalLaw C η R t hR : Measure (LocalPosition C × BinaryConfiguration)).real
      (binaryRightVacuumBadSet C r κ) =
      ((2 * R : ℝ)⁻¹) * ∑ a ∈ centralSample R,
        if 2 + κ < (a : ℝ) / t ∧ η (a + r) = 1 then (1 : ℝ) else 0 := by
  rw [centralEmpiricalLaw_real_apply _ _ _ _ _
    (isOpen_binaryRightVacuumBadSet C r κ).measurableSet]
  apply congrArg (fun X : ℝ => ((2 * (R : ℝ))⁻¹) * X)
  apply Finset.sum_congr rfl
  intro a ha
  rw [centralObservation_mem_rightVacuum_bad hη (hpos a ha) r κ]
  by_cases h : 2 + κ < (a : ℝ) / t ∧ η (a + r) = 1 <;> simp [h]

/-- Exact left exterior-defect count. -/
theorem centralEmpiricalLaw_real_leftVacuum {C : ℝ} [Fact (0 < C)]
    {η : ℤ → ℤ} (hη : ∀ j, η j = 0 ∨ η j = 1)
    (R : ℕ) (t : ℝ) (hR : 0 < R)
    (hpos : ∀ a ∈ centralSample R, |(a : ℝ) / t| ≤ C)
    (r : ℤ) (κ : ℝ) :
    (centralEmpiricalLaw C η R t hR : Measure (LocalPosition C × BinaryConfiguration)).real
      (binaryLeftVacuumBadSet C r κ) =
      ((2 * R : ℝ)⁻¹) * ∑ a ∈ centralSample R,
        if (a : ℝ) / t < -2 - κ ∧ η (a + r) = 0 then (1 : ℝ) else 0 := by
  rw [centralEmpiricalLaw_real_apply _ _ _ _ _
    (isOpen_binaryLeftVacuumBadSet C r κ).measurableSet]
  apply congrArg (fun X : ℝ => ((2 * (R : ℝ))⁻¹) * X)
  apply Finset.sum_congr rfl
  intro a ha
  rw [centralObservation_mem_leftVacuum_bad hη (hpos a ha) r κ]
  by_cases h : (a : ℝ) / t < -2 - κ ∧ η (a + r) = 0 <;> simp [h]

/-- Direct central limit from normalized combinatorial bad-window and
exterior-defect fractions. -/
theorem tendsto_centralEmpiricalLaw_binaryHookEvent_of_counts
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
      Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * ∑ a ∈ centralSample (R n),
        if |(a : ℝ) / t n| < 2 - (κ : ℝ) ∧
          (δ : ℝ) < integerDist ((h : ℝ) * arcsineDensity ((a : ℝ) / t n)) ∧
          translateConfiguration a (η n) ∉
            twoValueEvent (arcsineDensity ((a : ℝ) / t n)) r h
        then (1 : ℝ) else 0) atTop (𝓝 0))
    (hright : ∀ (r : ℤ) (κ : ℚ), 0 < κ →
      Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * ∑ a ∈ centralSample (R n),
        if 2 + (κ : ℝ) < (a : ℝ) / t n ∧ η n (a + r) = 1
        then (1 : ℝ) else 0) atTop (𝓝 0))
    (hleft : ∀ (r : ℤ) (κ : ℚ), 0 < κ →
      Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * ∑ a ∈ centralSample (R n),
        if (a : ℝ) / t n < -2 - (κ : ℝ) ∧ η n (a + r) = 0
        then (1 : ℝ) else 0) atTop (𝓝 0))
    (k : ℕ) :
    Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * ∑ a ∈ centralSample (R n),
      if translateConfiguration a (η n) ∈ hookEvent k then (1 : ℝ) else 0)
      atTop (𝓝 (centralHookLimit C k)) := by
  apply tendsto_centralEmpiricalLaw_binaryHookEvent η hη R t hR hRtop ht ht0
    hsupport hpos
  · intro r h hh κ δ hκ hδ
    have hsample : ∀ n, ∀ a ∈ centralSample (R n), |(a : ℝ) / t n| ≤ C := by
      intro n a ha
      apply hsupport
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Ico.mp ha).1, (Finset.mem_Ico.mp ha).2.le⟩
    simpa only [centralEmpiricalLaw_real_badWindow (hη _) _ _ _ (hsample _) r h
      (κ : ℝ) (δ : ℝ) (by exact_mod_cast hδ)] using hbad r h hh κ δ hκ hδ
  · intro r κ hκ
    have hsample : ∀ n, ∀ a ∈ centralSample (R n), |(a : ℝ) / t n| ≤ C := by
      intro n a ha
      apply hsupport
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Ico.mp ha).1, (Finset.mem_Ico.mp ha).2.le⟩
    simpa only [centralEmpiricalLaw_real_rightVacuum (hη _) _ _ _ (hsample _) r
      (κ : ℝ)] using hright r κ hκ
  · intro r κ hκ
    have hsample : ∀ n, ∀ a ∈ centralSample (R n), |(a : ℝ) / t n| ≤ C := by
      intro n a ha
      apply hsupport
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Ico.mp ha).1, (Finset.mem_Ico.mp ha).2.le⟩
    simpa only [centralEmpiricalLaw_real_leftVacuum (hη _) _ _ _ (hsample _) r
      (κ : ℝ)] using hleft r κ hκ

end LargestTypicalDegrees


namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

/-- m7-facing form of the direct central limit: the normalized cardinality of
`centralMayaHookStarts` tends to the explicit Sturmian integral. -/
theorem tendsto_centralMayaHookStarts_of_counts
    {C : ℝ} [Fact (0 < C)] (μ : ℕ → YoungDiagram)
    (R : ℕ → ℕ) (t : ℕ → ℝ)
    (hR : ∀ n, 0 < R n) (hRtop : Tendsto R atTop atTop)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0))
    (hsupport : ∀ n a, a ∈ Finset.Icc (-(R n : ℤ)) (R n : ℤ) →
      |(a : ℝ) / t n| ≤ C)
    (hpos : Tendsto (positionLaw ∘ fun n =>
      centralEmpiricalLaw C (eta (μ n)) (R n) (t n) (hR n))
      atTop (𝓝 (localUniformLaw C)))
    (hbad : ∀ (r : ℤ) (h : ℕ), 0 < h → ∀ (κ δ : ℚ), 0 < κ → 0 < δ →
      Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * ∑ a ∈ centralSample (R n),
        if |(a : ℝ) / t n| < 2 - (κ : ℝ) ∧
          (δ : ℝ) < integerDist ((h : ℝ) * arcsineDensity ((a : ℝ) / t n)) ∧
          translateConfiguration a (eta (μ n)) ∉
            twoValueEvent (arcsineDensity ((a : ℝ) / t n)) r h
        then (1 : ℝ) else 0) atTop (𝓝 0))
    (hright : ∀ (r : ℤ) (κ : ℚ), 0 < κ →
      Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * ∑ a ∈ centralSample (R n),
        if 2 + (κ : ℝ) < (a : ℝ) / t n ∧ eta (μ n) (a + r) = 1
        then (1 : ℝ) else 0) atTop (𝓝 0))
    (hleft : ∀ (r : ℤ) (κ : ℚ), 0 < κ →
      Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * ∑ a ∈ centralSample (R n),
        if (a : ℝ) / t n < -2 - (κ : ℝ) ∧ eta (μ n) (a + r) = 0
        then (1 : ℝ) else 0) atTop (𝓝 0))
    (k : ℕ) :
    Tendsto (fun n => ((centralMayaHookStarts (μ n) (R n) k).card : ℝ) /
      (2 * (R n : ℝ))) atTop (𝓝 (centralHookLimit C k)) := by
  have hmain := tendsto_centralEmpiricalLaw_binaryHookEvent_of_counts
    (fun n => eta (μ n)) (fun n j => eta_eq_zero_or_one (μ n) j)
    R t hR hRtop ht ht0 hsupport hpos hbad hright hleft k
  have heq : (fun n => ((centralMayaHookStarts (μ n) (R n) k).card : ℝ) /
      (2 * (R n : ℝ))) =
      (fun n => ((2 * (R n : ℝ))⁻¹) * ∑ a ∈ centralSample (R n),
        if translateConfiguration a (eta (μ n)) ∈ hookEvent k then (1 : ℝ) else 0) := by
    funext n
    rw [centralMayaHookStarts_card_eq_sum]
    push_cast
    simp only [centralSample, div_eq_mul_inv]
    ring
  rw [heq]
  exact hmain

end LargestTypicalDegrees
