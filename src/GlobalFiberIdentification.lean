import BulkFiberIdentification
import ExteriorFiberIdentification

/-!
# Global conditional-fiber identification
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise Real Nat

namespace LargestTypicalDegrees

lemma localUniformMeasure_preimage_singleton (C : ℝ) (r : ℝ) :
    localUniformMeasure C (Subtype.val ⁻¹' {r}) = 0 := by
  have hmap := congrArg (fun μ : Measure ℝ => μ {r}) (map_localUniformMeasure_subtype C)
  rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton r)] at hmap
  simpa using hmap

lemma ae_localUniform_ne (C : ℝ) [Fact (0 < C)] (r : ℝ) :
    ∀ᵐ x : LocalPosition C ∂localUniformMeasure C, (x : ℝ) ≠ r := by
  rw [ae_iff]
  have hset : {x : LocalPosition C | ¬(x : ℝ) ≠ r} = Subtype.val ⁻¹' {r} := by
    ext x
    simp
  rw [hset]
  exact localUniformMeasure_preimage_singleton C r

/-- Almost every conditional fiber of a cluster law is the canonical binary
Sturmian law at the arcsine density, on the bulk and on both exterior arms. -/
theorem ae_condKernel_eq_sturmBinaryLaw_arcsineDensity
    {C : ℝ} [Fact (0 < C)]
    {ρ : Measure (LocalPosition C × BinaryConfiguration)} [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = localUniformMeasure C)
    (hinv : Measure.map (Prod.map id binaryShift) ρ = ρ)
    (hbad : ∀ (r : ℤ) (h : ℕ), 0 < h → ∀ (κ δ : ℚ), 0 < κ → 0 < δ →
      ρ (binaryBadWindowSet C arcsineDensity r h (κ : ℝ) (δ : ℝ)) = 0)
    (hright : ∀ (r : ℤ) (κ : ℚ), 0 < κ →
      ρ (binaryRightVacuumBadSet C r (κ : ℝ)) = 0)
    (hleft : ∀ (r : ℤ) (κ : ℚ), 0 < κ →
      ρ (binaryLeftVacuumBadSet C r (κ : ℝ)) = 0) :
    ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
      ρ.condKernel x = sturmBinaryLaw (arcsineDensity x) := by
  have hbulk := ae_condKernel_eq_sturmBinaryLaw_of_badWindow_null hfst hinv hbad
  have hright' := ae_condKernel_eq_zero_sturmBinaryLaw_of_rightVacuum_null hfst hright
  have hleft' := ae_condKernel_eq_one_sturmBinaryLaw_of_leftVacuum_null hfst hleft
  filter_upwards [hbulk, hright', hleft', ae_localUniform_ne C (-2),
    ae_localUniform_ne C 2] with x hb hr hl hnm hp
  rcases lt_trichotomy (x : ℝ) (-2) with hx | hx | hx
  · rw [arcsineDensity_of_le_neg_two hx.le]
    exact hl hx
  · exact (hnm hx).elim
  · rcases lt_trichotomy (x : ℝ) 2 with hx2 | hx2 | hx2
    · exact hb ⟨hx, hx2⟩
    · exact (hp hx2).elim
    · rw [arcsineDensity_of_two_le hx2.le]
      exact hr hx2

end LargestTypicalDegrees
