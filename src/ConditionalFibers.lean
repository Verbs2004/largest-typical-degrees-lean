import BinarySturmian
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Conditional fibers of joint local laws

General disintegration lemmas used by the central crystallization argument.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise

namespace LargestTypicalDegrees

/-- A null measurable event for a finite joint law has null conditional
sections almost everywhere with respect to the first marginal. -/
theorem ae_condKernel_section_eq_zero_of_measure_zero
    {α : Type*} [MeasurableSpace α] {ρ : Measure (α × BinaryConfiguration)}
    [IsFiniteMeasure ρ] {S : Set (α × BinaryConfiguration)}
    (hS : MeasurableSet S) (hzero : ρ S = 0) :
    ∀ᵐ x ∂ρ.fst, ρ.condKernel x (Prod.mk x ⁻¹' S) = 0 := by
  have hInt : (∫⁻ x, ρ.condKernel x (Prod.mk x ⁻¹' S) ∂ρ.fst) = 0 := by
    rw [← Measure.compProd_apply hS, ρ.disintegrate, hzero]
  have hm : Measurable (fun x => ρ.condKernel x (Prod.mk x ⁻¹' S)) :=
    Kernel.measurable_kernel_prodMk_left hS
  exact (lintegral_eq_zero_iff hm).mp hInt

/-- Joint invariance under shifting only the binary coordinate disintegrates
into shift invariance of almost every conditional fiber. -/
theorem ae_measurePreserving_binaryShift_condKernel
    {α : Type*} [MeasurableSpace α] {ρ : Measure (α × BinaryConfiguration)}
    [IsFiniteMeasure ρ]
    (hinv : Measure.map (Prod.map id binaryShift) ρ = ρ) :
    ∀ᵐ x ∂ρ.fst, MeasurePreserving binaryShift (ρ.condKernel x) (ρ.condKernel x) := by
  have hcomp : ρ.fst ⊗ₘ (Kernel.map ρ.condKernel binaryShift) = ρ := by
    rw [Measure.compProd_map measurable_binaryShift, ρ.disintegrate]
    exact hinv
  have hae := eq_condKernel_of_measure_eq_compProd
    (Kernel.map ρ.condKernel binaryShift) hcomp.symm
  filter_upwards [hae] with x hx
  refine ⟨measurable_binaryShift, ?_⟩
  rw [Kernel.map_apply _ measurable_binaryShift] at hx
  exact hx

end LargestTypicalDegrees
