import LocalUniform
import ConditionalFibers
import BinaryBadWindow

/-!
# Identification of bulk conditional fibers

Null open bad-window events and joint shift invariance identify the conditional
fibers with the canonical binary Sturmian laws.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise Real Nat

namespace LargestTypicalDegrees

/-- Conditional-fiber identification in the open bulk.  The bad-window
probabilities are required at every positive rational margin, so only a
countable intersection of almost-everywhere statements is needed. -/
theorem ae_condKernel_eq_sturmBinaryLaw_of_badWindow_null
    {C : ℝ} [Fact (0 < C)]
    {ρ : Measure (LocalPosition C × BinaryConfiguration)} [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = localUniformMeasure C)
    (hinv : Measure.map (Prod.map id binaryShift) ρ = ρ)
    (hbad : ∀ (r : ℤ) (h : ℕ), 0 < h → ∀ (κ δ : ℚ), 0 < κ → 0 < δ →
      ρ (binaryBadWindowSet C arcsineDensity r h (κ : ℝ) (δ : ℝ)) = 0) :
    ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
      (x : ℝ) ∈ Set.Ioo (-2) 2 →
        ρ.condKernel x = sturmBinaryLaw (arcsineDensity x) := by
  have hshift : ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
      MeasurePreserving binaryShift (ρ.condKernel x) (ρ.condKernel x) := by
    rw [← hfst]
    exact ae_measurePreserving_binaryShift_condKernel hinv
  have hmargin (r : ℤ) (h : ℕ) (hh : 0 < h) (κ δ : ℚ) (hκ : 0 < κ) (hδ : 0 < δ) :
      ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
        (|(x : ℝ)| < 2 - (κ : ℝ) ∧
          (δ : ℝ) < integerDist ((h : ℝ) * arcsineDensity x)) →
          ρ.condKernel x (binaryTwoValueEvent (arcsineDensity x) r h) = 1 := by
    have hS : MeasurableSet (binaryBadWindowSet C arcsineDensity r h (κ : ℝ) (δ : ℝ)) :=
      (isOpen_binaryBadWindowSet continuous_arcsineDensity r h (κ : ℝ) (δ : ℝ)).measurableSet
    have hz := ae_condKernel_section_eq_zero_of_measure_zero hS (hbad r h hh κ δ hκ hδ)
    rw [hfst] at hz
    filter_upwards [hz] with x hx
    intro hreg
    have hsec : Prod.mk x ⁻¹' binaryBadWindowSet C arcsineDensity r h (κ : ℝ) (δ : ℝ) =
        (binaryTwoValueEvent (arcsineDensity x) r h)ᶜ := by
      ext ω
      simp only [Set.mem_preimage]
      rw [mem_binaryBadWindowSet_iff r h (κ : ℝ) (δ : ℝ) (by exact_mod_cast hδ) (x, ω)]
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
      exact and_iff_right hreg.1 |>.trans (and_iff_right hreg.2)
    rw [hsec] at hx
    apply (mem_ae_iff_prob_eq_one (measurableSet_binaryTwoValueEvent (arcsineDensity x) r h)).1
    change ∀ᵐ ω ∂ρ.condKernel x, ω ∈ binaryTwoValueEvent (arcsineDensity x) r h
    rw [ae_iff]
    exact hx
  have hrational (r : ℤ) (h : ℕ) (hh : 0 < h) :
      ∀ᵐ x : LocalPosition C ∂localUniformMeasure C, ∀ (κ δ : ℚ), 0 < κ → 0 < δ →
        (|(x : ℝ)| < 2 - (κ : ℝ) ∧
          (δ : ℝ) < integerDist ((h : ℝ) * arcsineDensity x)) →
          ρ.condKernel x (binaryTwoValueEvent (arcsineDensity x) r h) = 1 := by
    rw [ae_all_iff]
    intro κ
    rw [ae_all_iff]
    intro δ
    by_cases hκ : 0 < κ
    · by_cases hδ : 0 < δ
      · filter_upwards [hmargin r h hh κ δ hκ hδ] with x hx
        exact fun _ _ => hx
      · filter_upwards [] with x
        exact fun _ hδ' => (hδ hδ').elim
    · filter_upwards [] with x
      exact fun hκ' => (hκ hκ').elim
  have htwo (r : ℤ) (h : ℕ) (hh : 0 < h) :
      ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
        (x : ℝ) ∈ Set.Ioo (-2) 2 →
          ρ.condKernel x (binaryTwoValueEvent (arcsineDensity x) r h) = 1 := by
    filter_upwards [hrational r h hh, ae_irrational_arcsineDensity_localUniform C] with x hq hxi
    intro hxbulk
    have hpirr := hxi hxbulk
    have hm : (h : ℝ) * arcsineDensity (x : ℝ) ∉ Set.range Int.cast := by
      rintro ⟨z, hz⟩
      have hne : (h : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
      exact irrational_mul_intCast_ne_intCast hpirr hne z (by simpa using hz.symm)
    have hdist : 0 < integerDist ((h : ℝ) * arcsineDensity (x : ℝ)) := by
      rw [integerDist]
      apply abs_pos.mpr
      apply sub_ne_zero.mpr
      intro heq
      exact hm ⟨round ((h : ℝ) * arcsineDensity (x : ℝ)), heq.symm⟩
    have hxabs : |(x : ℝ)| < 2 := abs_lt.mpr hxbulk
    obtain ⟨κ : ℚ, hκ0, hκgap⟩ := exists_rat_btwn (K := ℝ) (show 0 < 2 - |(x : ℝ)| by linarith)
    obtain ⟨δ : ℚ, hδ0, hδlt⟩ := exists_rat_btwn (K := ℝ) hdist
    have hκ0' : 0 < κ := by exact_mod_cast hκ0
    have hδ0' : 0 < δ := by exact_mod_cast hδ0
    apply hq κ δ hκ0' hδ0'
    constructor
    · linarith
    · exact hδlt
  have htwoAll : ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
      ∀ (r : ℤ) (h : ℕ), 0 < h → (x : ℝ) ∈ Set.Ioo (-2) 2 →
        ρ.condKernel x (binaryTwoValueEvent (arcsineDensity x) r h) = 1 := by
    rw [ae_all_iff]
    intro r
    rw [ae_all_iff]
    intro h
    by_cases hh : 0 < h
    · filter_upwards [htwo r h hh] with x hx
      exact fun _ => hx
    · filter_upwards [] with x
      exact fun hpos _ => (hh hpos).elim
  filter_upwards [hshift, htwoAll, ae_irrational_arcsineDensity_localUniform C] with x hs ht hi
  intro hxbulk
  exact eq_sturmBinaryLaw_of_twoValueEvents (hi hxbulk) hs
    (fun r h hh => ht r h hh hxbulk)

end LargestTypicalDegrees
