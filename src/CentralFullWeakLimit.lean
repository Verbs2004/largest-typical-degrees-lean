import CentralCrystallizationDischarged

/-!
# Full joint central weak limit

Compactness supplies a cluster law.  The accepted bad-window and shift inputs
identify its first marginal and almost every conditional fiber.  Any two such
clusters are equal by disintegration, so the full empirical sequence converges
in the weak topology on probability measures.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise Real Nat BoundedContinuousFunction

namespace LargestTypicalDegrees

/-- First-marginal and conditional-fiber identification for an arbitrary
central cluster law. -/
theorem cluster_central_fst_condKernel
    {C : ℝ} [Fact (0 < C)]
    {μ : ℕ → ProbabilityMeasure (LocalPosition C × BinaryConfiguration)}
    {χ : ℕ → ℕ} {ν : ProbabilityMeasure (LocalPosition C × BinaryConfiguration)}
    (hlim : Tendsto (μ ∘ χ) atTop (𝓝 ν)) (hχ : Tendsto χ atTop atTop)
    (hpos : Tendsto (positionLaw ∘ μ) atTop (𝓝 (localUniformLaw C)))
    (hshift : ∀ g : (LocalPosition C × BinaryConfiguration) →ᵇ ℝ,
      Tendsto (fun n => (∫ z, g z ∂(localShiftLaw (μ n) : Measure _)) -
        ∫ z, g z ∂(μ n : Measure (LocalPosition C × BinaryConfiguration))) atTop (𝓝 0))
    (hbad : ∀ (r : ℤ) (h : ℕ), 0 < h → ∀ (κ δ : ℚ), 0 < κ → 0 < δ →
      Tendsto (fun n => (μ n : Measure (LocalPosition C × BinaryConfiguration))
        (binaryBadWindowSet C arcsineDensity r h (κ : ℝ) (δ : ℝ))) atTop (𝓝 0))
    (hright : ∀ (r : ℤ) (κ : ℚ), 0 < κ → Tendsto (fun n =>
      (μ n : Measure (LocalPosition C × BinaryConfiguration)) (binaryRightVacuumBadSet C r (κ : ℝ))) atTop (𝓝 0))
    (hleft : ∀ (r : ℤ) (κ : ℚ), 0 < κ → Tendsto (fun n =>
      (μ n : Measure (LocalPosition C × BinaryConfiguration)) (binaryLeftVacuumBadSet C r (κ : ℝ))) atTop (𝓝 0)) :
    (ν : Measure (LocalPosition C × BinaryConfiguration)).fst = localUniformMeasure C ∧
      ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
        (ν : Measure (LocalPosition C × BinaryConfiguration)).condKernel x = sturmBinaryLaw (arcsineDensity x) := by
  have hlimpos : Tendsto (positionLaw ∘ (μ ∘ χ)) atTop (𝓝 (positionLaw ν)) := by
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim continuous_fst
  have hpos' : Tendsto (positionLaw ∘ (μ ∘ χ)) atTop (𝓝 (localUniformLaw C)) :=
    hpos.comp hχ
  have hposEq : positionLaw ν = localUniformLaw C := tendsto_nhds_unique hlimpos hpos'
  have hfst : (ν : Measure (LocalPosition C × BinaryConfiguration)).fst = localUniformMeasure C :=
    congrArg ProbabilityMeasure.toMeasure hposEq
  have hshiftEq : localShiftLaw ν = ν :=
    map_localBinaryShift_eq_of_cluster hlim hχ hshift
  have hinv : Measure.map localBinaryShift (ν : Measure (LocalPosition C × BinaryConfiguration)) = (ν : Measure (LocalPosition C × BinaryConfiguration)) :=
    congrArg ProbabilityMeasure.toMeasure hshiftEq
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
  exact ⟨hfst, ae_condKernel_eq_sturmBinaryLaw_arcsineDensity hfst hinv
    hbad0 hright0 hleft0⟩

/-- Two clusters satisfying the central input estimates coincide. -/
theorem central_cluster_eq_of_inputs
    {C : ℝ} [Fact (0 < C)]
    {μ : ℕ → ProbabilityMeasure (LocalPosition C × BinaryConfiguration)}
    {χ ξ : ℕ → ℕ} {ν ρ : ProbabilityMeasure (LocalPosition C × BinaryConfiguration)}
    (hν : Tendsto (μ ∘ χ) atTop (𝓝 ν)) (hχ : Tendsto χ atTop atTop)
    (hρ : Tendsto (μ ∘ ξ) atTop (𝓝 ρ)) (hξ : Tendsto ξ atTop atTop)
    (hpos : Tendsto (positionLaw ∘ μ) atTop (𝓝 (localUniformLaw C)))
    (hshift : ∀ g : (LocalPosition C × BinaryConfiguration) →ᵇ ℝ,
      Tendsto (fun n => (∫ z, g z ∂(localShiftLaw (μ n) : Measure _)) -
        ∫ z, g z ∂(μ n : Measure (LocalPosition C × BinaryConfiguration))) atTop (𝓝 0))
    (hbad : ∀ (r : ℤ) (h : ℕ), 0 < h → ∀ (κ δ : ℚ), 0 < κ → 0 < δ →
      Tendsto (fun n => (μ n : Measure (LocalPosition C × BinaryConfiguration))
        (binaryBadWindowSet C arcsineDensity r h (κ : ℝ) (δ : ℝ))) atTop (𝓝 0))
    (hright : ∀ (r : ℤ) (κ : ℚ), 0 < κ → Tendsto (fun n =>
      (μ n : Measure (LocalPosition C × BinaryConfiguration)) (binaryRightVacuumBadSet C r (κ : ℝ))) atTop (𝓝 0))
    (hleft : ∀ (r : ℤ) (κ : ℚ), 0 < κ → Tendsto (fun n =>
      (μ n : Measure (LocalPosition C × BinaryConfiguration)) (binaryLeftVacuumBadSet C r (κ : ℝ))) atTop (𝓝 0)) :
    ν = ρ := by
  obtain ⟨hfstν, haeν⟩ := cluster_central_fst_condKernel hν hχ hpos hshift
    hbad hright hleft
  obtain ⟨hfstρ, haeρ⟩ := cluster_central_fst_condKernel hρ hξ hpos hshift
    hbad hright hleft
  apply ProbabilityMeasure.toMeasure_injective
  calc
    (ν : Measure (LocalPosition C × BinaryConfiguration)) = (ν : Measure (LocalPosition C × BinaryConfiguration)).fst ⊗ₘ (ν : Measure (LocalPosition C × BinaryConfiguration)).condKernel :=
      ((ν : Measure (LocalPosition C × BinaryConfiguration)).disintegrate _).symm
    _ = localUniformMeasure C ⊗ₘ (ν : Measure (LocalPosition C × BinaryConfiguration)).condKernel := by rw [hfstν]
    _ = localUniformMeasure C ⊗ₘ (ρ : Measure (LocalPosition C × BinaryConfiguration)).condKernel :=
      Measure.compProd_congr
        (Filter.EventuallyEq.trans haeν (Filter.EventuallyEq.symm haeρ))
    _ = (ρ : Measure (LocalPosition C × BinaryConfiguration)).fst ⊗ₘ (ρ : Measure (LocalPosition C × BinaryConfiguration)).condKernel := by rw [hfstρ]
    _ = (ρ : Measure (LocalPosition C × BinaryConfiguration)) := (ρ : Measure (LocalPosition C × BinaryConfiguration)).disintegrate _

/-- **Full central weak limit.**  There is one probability-law limit for all
bounded continuous joint observables, with explicit uniform position marginal
and arcsine/Sturmian conditional fibers. -/
theorem exists_centralWeakLimit
    {C : ℝ} [Fact (0 < C)]
    (μ : ℕ → ProbabilityMeasure (LocalPosition C × BinaryConfiguration))
    (hpos : Tendsto (positionLaw ∘ μ) atTop (𝓝 (localUniformLaw C)))
    (hshift : ∀ g : (LocalPosition C × BinaryConfiguration) →ᵇ ℝ,
      Tendsto (fun n => (∫ z, g z ∂(localShiftLaw (μ n) : Measure _)) -
        ∫ z, g z ∂(μ n : Measure (LocalPosition C × BinaryConfiguration))) atTop (𝓝 0))
    (hbad : ∀ (r : ℤ) (h : ℕ), 0 < h → ∀ (κ δ : ℚ), 0 < κ → 0 < δ →
      Tendsto (fun n => (μ n : Measure (LocalPosition C × BinaryConfiguration))
        (binaryBadWindowSet C arcsineDensity r h (κ : ℝ) (δ : ℝ))) atTop (𝓝 0))
    (hright : ∀ (r : ℤ) (κ : ℚ), 0 < κ → Tendsto (fun n =>
      (μ n : Measure (LocalPosition C × BinaryConfiguration)) (binaryRightVacuumBadSet C r (κ : ℝ))) atTop (𝓝 0))
    (hleft : ∀ (r : ℤ) (κ : ℚ), 0 < κ → Tendsto (fun n =>
      (μ n : Measure (LocalPosition C × BinaryConfiguration)) (binaryLeftVacuumBadSet C r (κ : ℝ))) atTop (𝓝 0)) :
    ∃ ν : ProbabilityMeasure (LocalPosition C × BinaryConfiguration),
      Tendsto μ atTop (𝓝 ν) ∧
      (ν : Measure (LocalPosition C × BinaryConfiguration)).fst = localUniformMeasure C ∧
      ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
        (ν : Measure (LocalPosition C × BinaryConfiguration)).condKernel x = sturmBinaryLaw (arcsineDensity x) := by
  obtain ⟨ν, χ, hχ, hlim⟩ := exists_subseq_tendsto_probabilityMeasure μ
  have hχtop : Tendsto χ atTop atTop := hχ.tendsto_atTop
  have hprops := cluster_central_fst_condKernel hlim hχtop hpos hshift hbad hright hleft
  refine ⟨ν, ?_, hprops⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ρ, ψ, hψ, hlimρ⟩ := exists_subseq_tendsto_probabilityMeasure (μ ∘ ns)
  have hlimρ' : Tendsto (μ ∘ (ns ∘ ψ)) atTop (𝓝 ρ) := by
    simpa [Function.comp_def] using hlimρ
  have heq : ρ = ν := central_cluster_eq_of_inputs hlimρ' (hns.comp hψ.tendsto_atTop)
    hlim hχtop hpos hshift hbad hright hleft
  exact ⟨ψ, by simpa [heq, Function.comp_def] using hlimρ⟩

/-- Full joint weak limit for the concrete Maya empirical laws, with the
position and three bad-fraction hypotheses discharged by the new count
estimates.  Residual energy and exterior discrepancy remain explicit. -/
theorem exists_centralEmpiricalWeakLimit_of_residualEnergy_discrepancy
    {C : ℝ} [Fact (0 < C)] (μ : ℕ → YoungDiagram)
    (R : ℕ → ℕ) (t : ℕ → ℝ)
    (hR : ∀ n, 0 < R n) (hRtop : Tendsto R atTop atTop)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0))
    (hsupport : ∀ n a, a ∈ Finset.Icc (-(R n : ℤ)) (R n : ℤ) →
      |(a : ℝ) / t n| ≤ C)
    (hRt : Tendsto (fun n => (R n : ℝ) / t n) atTop (𝓝 C))
    (S : ℕ → ℕ) (hSt : Tendsto (fun n => (S n : ℝ) / t n) atTop (𝓝 2))
    (henergy : ∀ (r : ℤ) (h : ℕ), 0 < h →
      Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) *
        centralResidualEnergy (R n) r h (eta (μ n)) (smoothedArcsine (t n)))
        atTop (𝓝 0))
    (B : ℕ → ℝ)
    (hRcard : ∀ᶠ n in atTop, S n ≤ (μ n).card)
    (hleft : ∀ᶠ n in atTop,
      |mayaCumulativeDiscrepancy (μ n) (-(S n : ℤ))| ≤ B n)
    (hright : ∀ᶠ n in atTop,
      |mayaCumulativeDiscrepancy (μ n) (S n : ℤ)| ≤ B n)
    (hB0 : Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * B n) atTop (𝓝 0)) :
    ∃ ν : ProbabilityMeasure (LocalPosition C × BinaryConfiguration),
      Tendsto (fun n => centralEmpiricalLaw C (eta (μ n)) (R n) (t n) (hR n))
        atTop (𝓝 ν) ∧
      (ν : Measure (LocalPosition C × BinaryConfiguration)).fst = localUniformMeasure C ∧
      ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
        (ν : Measure (LocalPosition C × BinaryConfiguration)).condKernel x =
          sturmBinaryLaw (arcsineDensity x) := by
  have hpos := tendsto_positionLaw_centralEmpiricalLaw (fun n => eta (μ n))
    R t hR ht ht0 hRt
  have hshift : ∀ g : (LocalPosition C × BinaryConfiguration) →ᵇ ℝ,
      Tendsto (fun n =>
        (∫ z, g z ∂(localShiftLaw (centralEmpiricalLaw C (eta (μ n))
          (R n) (t n) (hR n)) : Measure _)) -
        ∫ z, g z ∂(centralEmpiricalLaw C (eta (μ n)) (R n) (t n) (hR n) : Measure _))
        atTop (𝓝 0) := by
    intro g
    exact tendsto_centralEmpiricalLaw_integral_shift_sub (fun n => eta (μ n))
      R t hR hRtop ht ht0 hsupport g
  apply exists_centralWeakLimit _ hpos hshift
  · intro r h hh κ δ hκ hδ
    apply tendsto_measure_of_tendsto_real
    have hκ' : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
    have hδ' : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
    have hreal := tendsto_centralBadWindowFraction_arcsine_of_residual R hR t ht ht0
      (fun n => eta (μ n)) r h (κ : ℝ) (δ : ℝ) hκ' hδ' (henergy r h hh)
    have hsample : ∀ n, ∀ a ∈ centralSample (R n), |(a : ℝ) / t n| ≤ C := by
      intro n a ha
      apply hsupport
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Ico.mp ha).1, (Finset.mem_Ico.mp ha).2.le⟩
    simpa only [centralEmpiricalLaw_real_badWindow
      (fun j => eta_eq_zero_or_one (μ _) j) _ _ _ (hsample _) r h
      (κ : ℝ) (δ : ℝ) hδ'] using hreal
  · intro r κ hκ
    apply tendsto_measure_of_tendsto_real
    have hκ' : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
    have hreal := tendsto_centralRightBadFraction_of_discrepancy μ R S t ht ht0 hSt B r
      (κ : ℝ) hκ' hRcard hright hB0
    have hsample : ∀ n, ∀ a ∈ centralSample (R n), |(a : ℝ) / t n| ≤ C := by
      intro n a ha
      apply hsupport
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Ico.mp ha).1, (Finset.mem_Ico.mp ha).2.le⟩
    simpa only [centralEmpiricalLaw_real_rightVacuum
      (fun j => eta_eq_zero_or_one (μ _) j) _ _ _ (hsample _) r
      (κ : ℝ)] using hreal
  · intro r κ hκ
    apply tendsto_measure_of_tendsto_real
    have hκ' : (0 : ℝ) < (κ : ℝ) := by exact_mod_cast hκ
    have hreal := tendsto_centralLeftBadFraction_of_discrepancy μ R S t ht ht0 hSt B r
      (κ : ℝ) hκ' hleft hB0
    have hsample : ∀ n, ∀ a ∈ centralSample (R n), |(a : ℝ) / t n| ≤ C := by
      intro n a ha
      apply hsupport
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Ico.mp ha).1, (Finset.mem_Ico.mp ha).2.le⟩
    simpa only [centralEmpiricalLaw_real_leftVacuum
      (fun j => eta_eq_zero_or_one (μ _) j) _ _ _ (hsample _) r
      (κ : ℝ)] using hreal

end LargestTypicalDegrees
