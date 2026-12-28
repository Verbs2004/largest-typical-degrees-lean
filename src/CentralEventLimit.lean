import BinaryHookEvent
import CentralCompactness

/-!
# Central fixed-lag limit from finite empirical inputs

Compactness and the conditional-fiber theorem turn finite bad-event and shift
estimates into the actual fixed-lag empirical limit.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise Real Nat BoundedContinuousFunction

namespace LargestTypicalDegrees

/-- Shift only the binary coordinate of a local observation. -/
def localBinaryShift {C : ℝ} : LocalPosition C × BinaryConfiguration →
    LocalPosition C × BinaryConfiguration := Prod.map id binaryShift

lemma continuous_localBinaryShift {C : ℝ} : Continuous (@localBinaryShift C) :=
  continuous_id.prodMap continuous_binaryShift

lemma measurable_localBinaryShift {C : ℝ} : Measurable (@localBinaryShift C) :=
  continuous_localBinaryShift.measurable

/-- First-marginal and shifted laws, packaged as probability measures. -/
noncomputable def positionLaw {C : ℝ} (μ : ProbabilityMeasure (LocalPosition C × BinaryConfiguration)) :
    ProbabilityMeasure (LocalPosition C) := μ.map measurable_fst.aemeasurable

noncomputable def localShiftLaw {C : ℝ} (μ : ProbabilityMeasure (LocalPosition C × BinaryConfiguration)) :
    ProbabilityMeasure (LocalPosition C × BinaryConfiguration) :=
  μ.map measurable_localBinaryShift.aemeasurable

@[simp] lemma positionLaw_toMeasure {C : ℝ}
    (μ : ProbabilityMeasure (LocalPosition C × BinaryConfiguration)) :
    (positionLaw μ : Measure (LocalPosition C)) = (μ : Measure (LocalPosition C × BinaryConfiguration)).fst := rfl

@[simp] lemma localShiftLaw_toMeasure {C : ℝ}
    (μ : ProbabilityMeasure (LocalPosition C × BinaryConfiguration)) :
    (localShiftLaw μ : Measure (LocalPosition C × BinaryConfiguration)) = Measure.map localBinaryShift (μ : Measure (LocalPosition C × BinaryConfiguration)) := rfl

/-- A weak cluster limit is shift invariant when the empirical shift-average
differences tend to zero for every bounded continuous test function. -/
theorem map_localBinaryShift_eq_of_cluster {C : ℝ}
    {μ : ℕ → ProbabilityMeasure (LocalPosition C × BinaryConfiguration)}
    {χ : ℕ → ℕ} {ν : ProbabilityMeasure (LocalPosition C × BinaryConfiguration)}
    (hlim : Tendsto (μ ∘ χ) atTop (𝓝 ν)) (hχ : Tendsto χ atTop atTop)
    (hshift : ∀ g : (LocalPosition C × BinaryConfiguration) →ᵇ ℝ,
      Tendsto (fun n => (∫ z, g z ∂(localShiftLaw (μ n) : Measure (LocalPosition C × BinaryConfiguration))) -
        ∫ z, g z ∂(μ n : Measure (LocalPosition C × BinaryConfiguration))) atTop (𝓝 0)) :
    localShiftLaw ν = ν := by
  have hlimS : Tendsto (localShiftLaw ∘ (μ ∘ χ)) atTop (𝓝 (localShiftLaw ν)) := by
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
      continuous_localBinaryShift
  have hlimS' : Tendsto (localShiftLaw ∘ (μ ∘ χ)) atTop (𝓝 ν) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    have hdiff := (hshift g).comp hχ
    have hbase := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim g)
    simpa [Function.comp_def] using hdiff.add hbase
  exact tendsto_nhds_unique hlimS hlimS'

/-- The fixed-lag probability of any cluster law is the explicit Sturmian
integral, given the three finite empirical input families. -/
theorem measureReal_cluster_binaryHookEvent
    {C : ℝ} [Fact (0 < C)]
    {μ : ℕ → ProbabilityMeasure (LocalPosition C × BinaryConfiguration)}
    {χ : ℕ → ℕ} {ν : ProbabilityMeasure (LocalPosition C × BinaryConfiguration)}
    (hlim : Tendsto (μ ∘ χ) atTop (𝓝 ν)) (hχ : Tendsto χ atTop atTop)
    (hpos : Tendsto (positionLaw ∘ μ) atTop (𝓝 (localUniformLaw C)))
    (hshift : ∀ g : (LocalPosition C × BinaryConfiguration) →ᵇ ℝ,
      Tendsto (fun n => (∫ z, g z ∂(localShiftLaw (μ n) : Measure (LocalPosition C × BinaryConfiguration))) -
        ∫ z, g z ∂(μ n : Measure (LocalPosition C × BinaryConfiguration))) atTop (𝓝 0))
    (hbad : ∀ (r : ℤ) (h : ℕ), 0 < h → ∀ (κ δ : ℚ), 0 < κ → 0 < δ →
      Tendsto (fun n => (μ n : Measure (LocalPosition C × BinaryConfiguration))
        (binaryBadWindowSet C arcsineDensity r h (κ : ℝ) (δ : ℝ))) atTop (𝓝 0))
    (hright : ∀ (r : ℤ) (κ : ℚ), 0 < κ → Tendsto (fun n =>
      (μ n : Measure (LocalPosition C × BinaryConfiguration)) (binaryRightVacuumBadSet C r (κ : ℝ))) atTop (𝓝 0))
    (hleft : ∀ (r : ℤ) (κ : ℚ), 0 < κ → Tendsto (fun n =>
      (μ n : Measure (LocalPosition C × BinaryConfiguration)) (binaryLeftVacuumBadSet C r (κ : ℝ))) atTop (𝓝 0))
    (k : ℕ) :
    (ν : Measure (LocalPosition C × BinaryConfiguration)).real (Set.univ ×ˢ binaryHookEvent k) = centralHookLimit C k := by
  have hlimpos : Tendsto (positionLaw ∘ (μ ∘ χ)) atTop (𝓝 (positionLaw ν)) := by
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_fst
  have hpos' : Tendsto (positionLaw ∘ (μ ∘ χ)) atTop (𝓝 (localUniformLaw C)) :=
    hpos.comp hχ
  have hposEq : positionLaw ν = localUniformLaw C := tendsto_nhds_unique hlimpos hpos'
  have hfst : (ν : Measure (LocalPosition C × BinaryConfiguration)).fst = localUniformMeasure C := by
    exact congrArg ProbabilityMeasure.toMeasure hposEq
  have hshiftEq : localShiftLaw ν = ν :=
    map_localBinaryShift_eq_of_cluster hlim hχ hshift
  have hinv : Measure.map localBinaryShift (ν : Measure (LocalPosition C × BinaryConfiguration)) = (ν : Measure (LocalPosition C × BinaryConfiguration)) := by
    exact congrArg ProbabilityMeasure.toMeasure hshiftEq
  have hbad0 : ∀ (r : ℤ) (h : ℕ), 0 < h → ∀ (κ δ : ℚ), 0 < κ → 0 < δ →
      (ν : Measure (LocalPosition C × BinaryConfiguration)) (binaryBadWindowSet C arcsineDensity r h (κ : ℝ) (δ : ℝ)) = 0 := by
    intro r h hh κ δ hκ hδ
    apply measure_open_eq_zero_of_tendsto hlim
      (isOpen_binaryBadWindowSet continuous_arcsineDensity r h (κ : ℝ) (δ : ℝ))
    exact (hbad r h hh κ δ hκ hδ).comp hχ
  have hright0 : ∀ (r : ℤ) (κ : ℚ), 0 < κ →
      (ν : Measure (LocalPosition C × BinaryConfiguration)) (binaryRightVacuumBadSet C r (κ : ℝ)) = 0 := by
    intro r κ hκ
    apply measure_open_eq_zero_of_tendsto hlim (isOpen_binaryRightVacuumBadSet C r (κ : ℝ))
    exact (hright r κ hκ).comp hχ
  have hleft0 : ∀ (r : ℤ) (κ : ℚ), 0 < κ →
      (ν : Measure (LocalPosition C × BinaryConfiguration)) (binaryLeftVacuumBadSet C r (κ : ℝ)) = 0 := by
    intro r κ hκ
    apply measure_open_eq_zero_of_tendsto hlim (isOpen_binaryLeftVacuumBadSet C r (κ : ℝ))
    exact (hleft r κ hκ).comp hχ
  have hae := ae_condKernel_eq_sturmBinaryLaw_arcsineDensity hfst hinv hbad0 hright0 hleft0
  exact measureReal_univ_prod_binaryHookEvent_of_fibers hfst hae k

/-- **Central fixed-lag empirical limit.**  Every subsequence has a further
subsequence whose lag-`k` probability tends to the same explicit integral, so
the full sequence converges. -/
theorem tendsto_empirical_binaryHookEvent
    {C : ℝ} [Fact (0 < C)]
    (μ : ℕ → ProbabilityMeasure (LocalPosition C × BinaryConfiguration))
    (hpos : Tendsto (positionLaw ∘ μ) atTop (𝓝 (localUniformLaw C)))
    (hshift : ∀ g : (LocalPosition C × BinaryConfiguration) →ᵇ ℝ,
      Tendsto (fun n => (∫ z, g z ∂(localShiftLaw (μ n) : Measure (LocalPosition C × BinaryConfiguration))) -
        ∫ z, g z ∂(μ n : Measure (LocalPosition C × BinaryConfiguration))) atTop (𝓝 0))
    (hbad : ∀ (r : ℤ) (h : ℕ), 0 < h → ∀ (κ δ : ℚ), 0 < κ → 0 < δ →
      Tendsto (fun n => (μ n : Measure (LocalPosition C × BinaryConfiguration))
        (binaryBadWindowSet C arcsineDensity r h (κ : ℝ) (δ : ℝ))) atTop (𝓝 0))
    (hright : ∀ (r : ℤ) (κ : ℚ), 0 < κ → Tendsto (fun n =>
      (μ n : Measure (LocalPosition C × BinaryConfiguration)) (binaryRightVacuumBadSet C r (κ : ℝ))) atTop (𝓝 0))
    (hleft : ∀ (r : ℤ) (κ : ℚ), 0 < κ → Tendsto (fun n =>
      (μ n : Measure (LocalPosition C × BinaryConfiguration)) (binaryLeftVacuumBadSet C r (κ : ℝ))) atTop (𝓝 0))
    (k : ℕ) :
    Tendsto (fun n => (μ n : Measure (LocalPosition C × BinaryConfiguration)).real (Set.univ ×ˢ binaryHookEvent k))
      atTop (𝓝 (centralHookLimit C k)) := by
  refine tendsto_of_subseq_tendsto (fun ns hns => ?_)
  obtain ⟨ν, ms, hms, hlim⟩ := exists_subseq_tendsto_probabilityMeasure (μ ∘ ns)
  have hlim' : Tendsto (μ ∘ (ns ∘ ms)) atTop (𝓝 ν) := by
    simpa [Function.comp_def] using hlim
  have hcluster := measureReal_cluster_binaryHookEvent hlim' (hns.comp hms.tendsto_atTop)
    hpos hshift hbad hright hleft k
  have hE : IsClopen ((Set.univ : Set (LocalPosition C)) ×ˢ binaryHookEvent k) :=
    isClopen_univ.prod (isClopen_binaryHookEvent k)
  have hev := tendsto_measure_clopen hlim hE
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure (LocalPosition C × BinaryConfiguration))
    (Set.univ ×ˢ binaryHookEvent k))).comp hev
  rw [show ((ν : Measure (LocalPosition C × BinaryConfiguration)) (Set.univ ×ˢ binaryHookEvent k)).toReal =
    (ν : Measure (LocalPosition C × BinaryConfiguration)).real (Set.univ ×ˢ binaryHookEvent k) from rfl, hcluster] at hreal
  exact ⟨ms, by simpa [Function.comp_def, measureReal_def] using hreal⟩

end LargestTypicalDegrees
