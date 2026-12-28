import BinaryBadWindow

/-!
# Normalized Lebesgue measure on a compact position window
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise

namespace LargestTypicalDegrees

noncomputable instance localPositionMeasureSpace (C : ℝ) : MeasureSpace (LocalPosition C) :=
  Measure.Subtype.measureSpace

/-- Lebesgue measure on `[-C,C]`, normalized to total mass one. -/
noncomputable def localUniformMeasure (C : ℝ) : Measure (LocalPosition C) :=
  (volume (Set.univ : Set (LocalPosition C)))⁻¹ • volume

instance localUniform_isProbability (C : ℝ) [Fact (0 < C)] :
    IsProbabilityMeasure (localUniformMeasure C) where
  measure_univ := by
    rw [localUniformMeasure, Measure.smul_apply,
      Measure.Subtype.volume_univ nullMeasurableSet_Icc, smul_eq_mul]
    apply ENNReal.inv_mul_cancel
    · rw [Real.volume_Icc]
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      linarith [Fact.out (p := (0 : ℝ) < C)]
    · rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top

/-- The normalized base law packaged in `ProbabilityMeasure`. -/
noncomputable def localUniformLaw (C : ℝ) [Fact (0 < C)] : ProbabilityMeasure (LocalPosition C) :=
  ⟨localUniformMeasure C, inferInstance⟩

@[simp] theorem localUniformLaw_toMeasure (C : ℝ) [Fact (0 < C)] :
    (localUniformLaw C : Measure (LocalPosition C)) = localUniformMeasure C := rfl

/-- The image of the normalized subtype law is normalized Lebesgue measure on
the real interval. -/
theorem map_localUniformMeasure_subtype (C : ℝ) :
    Measure.map Subtype.val (localUniformMeasure C) =
      (volume (Set.Icc (-C) C))⁻¹ • volume.restrict (Set.Icc (-C) C) := by
  have huniv : (volume (Set.univ : Set (LocalPosition C))) = volume (Set.Icc (-C) C) :=
    Measure.Subtype.volume_univ nullMeasurableSet_Icc
  rw [localUniformMeasure, Measure.map_smul, huniv]
  congr 1
  exact (measurePreserving_subtype_coe measurableSet_Icc).map_eq

/-- Almost every position in the open bulk has irrational arcsine density,
also after normalization of the base law. -/
theorem ae_irrational_arcsineDensity_localUniform (C : ℝ) [Fact (0 < C)] :
    ∀ᵐ x : LocalPosition C ∂localUniformMeasure C,
      (x : ℝ) ∈ Set.Ioo (-2) 2 → Irrational (arcsineDensity x) := by
  have hrestrict : ∀ᵐ x : ℝ ∂volume.restrict (Set.Icc (-C) C),
      x ∈ Set.Ioo (-2) 2 → Irrational (arcsineDensity x) := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [ae_irrational_arcsineDensity_on_Ioo] with x hx _
    exact hx
  have hvol : ∀ᵐ x : LocalPosition C ∂volume,
      (x : ℝ) ∈ Set.Ioo (-2) 2 → Irrational (arcsineDensity x) := by
    rw [volume_set_coe_def]
    exact (ae_restrict_iff_subtype measurableSet_Icc).mp hrestrict
  exact Measure.ae_smul_measure hvol _

end LargestTypicalDegrees
