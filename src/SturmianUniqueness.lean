import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-!
# Unique invariance for irrational circle rotations

This file supplies the measure-theoretic engine for the characterization of
Sturmian laws.  The proof uses Fourier characters and finite-measure
extensionality; no ergodic-decomposition theorem is needed.
-/

noncomputable section

open Set Function Filter MeasureTheory MeasureTheory.Measure
open scoped Pointwise Topology ENNReal BoundedContinuousFunction

namespace LargestTypicalDegrees

variable {T : ℝ} [Fact (0 < T)]

/-- A continuous function on the compact additive circle is integrable against
any finite measure. -/
lemma integrable_continuousAddCircle {μ : Measure (AddCircle T)} [IsFiniteMeasure μ]
    (f : C(AddCircle T, ℂ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

omit [Fact (0 < T)] in
/-- Invariance of a measure under translation gives invariance of every
continuous complex integral. -/
lemma integral_comp_add_left_of_measurePreserving {μ : Measure (AddCircle T)}
    {a : AddCircle T} (hμ : MeasurePreserving (a + ·) μ μ)
    (f : C(AddCircle T, ℂ)) :
    (∫ x, f (a + x) ∂μ) = ∫ x, f x ∂μ := by
  exact hμ.integral_comp (MeasurableEquiv.addLeft a).measurableEmbedding f

/-- A nonzero integer multiple of an infinite-order circle element never has
trivial character value. -/
lemma toCircle_zsmul_ne_one {a : AddCircle T} (ha : addOrderOf a = 0)
    {n : ℤ} (hn : n ≠ 0) :
    (AddCircle.toCircle (n • a) : ℂ) ≠ 1 := by
  intro hc
  have hc' : AddCircle.toCircle (n • a) = 1 := Circle.ext hc
  have hna : n • a = 0 := by
    apply AddCircle.injective_toCircle (Fact.out (p := 0 < T)).ne'
    simpa using hc'
  have hdvd : (addOrderOf a : ℤ) ∣ n := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hna
  have : n = 0 := by simpa [ha] using hdvd
  exact hn this

/-- Under a translation-invariant probability measure of infinite order, every
nonconstant Fourier character has integral zero. -/
lemma integral_fourier_eq_zero {μ : Measure (AddCircle T)} [IsProbabilityMeasure μ]
    {a : AddCircle T} (ha : addOrderOf a = 0)
    (hμ : MeasurePreserving (a + ·) μ μ) {n : ℤ} (hn : n ≠ 0) :
    (∫ x, fourier n x ∂μ) = 0 := by
  have hinv := integral_comp_add_left_of_measurePreserving hμ (fourier n)
  have hpoint (x : AddCircle T) :
      fourier n (a + x) = (AddCircle.toCircle (n • a) : ℂ) * fourier n x := by
    simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  simp_rw [hpoint] at hinv
  rw [integral_const_mul] at hinv
  have hc := toCircle_zsmul_ne_one (T := T) ha hn
  have hfactor : ((AddCircle.toCircle (n • a) : ℂ) - 1) *
      (∫ x, fourier n x ∂μ) = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero]
    exact hinv
  rcases mul_eq_zero.mp hfactor with hc' | hint
  · exact (hc (sub_eq_zero.mp hc')).elim
  · exact hint

/-- The Fourier algebra, viewed as a star algebra of bounded continuous
functions on the compact circle. -/
def boundedFourierSubalgebra : StarSubalgebra ℂ (AddCircle T →ᵇ ℂ) :=
  StarSubalgebra.comap (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)
    fourierSubalgebra

/-- Equality of all Fourier-character integrals extends to the whole Fourier
algebra by linearity. -/
lemma integral_eq_of_mem_fourierSubalgebra {μ ν : Measure (AddCircle T)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℤ, (∫ x, fourier n x ∂μ) = ∫ x, fourier n x ∂ν)
    {f : C(AddCircle T, ℂ)} (hf : f ∈ fourierSubalgebra) :
    (∫ x, f x ∂μ) = ∫ x, f x ∂ν := by
  change f ∈ fourierSubalgebra.toSubalgebra.toSubmodule at hf
  rw [fourierSubalgebra_coe] at hf
  refine Submodule.span_induction
    (p := fun f _ => (∫ x, f x ∂μ) = ∫ x, f x ∂ν) ?_ ?_ ?_ ?_ hf
  · intro g hg
    rcases hg with ⟨n, rfl⟩
    exact h n
  · simp
  · intro f g _ _ hf hg
    simp only [ContinuousMap.coe_add, Pi.add_apply]
    rw [integral_add (integrable_continuousAddCircle f) (integrable_continuousAddCircle g),
      integral_add (integrable_continuousAddCircle f) (integrable_continuousAddCircle g),
      hf, hg]
  · intro c f _ hf
    simp only [ContinuousMap.coe_smul, Pi.smul_apply]
    rw [integral_smul, integral_smul, hf]

/-- Forgetting boundedness identifies the bounded Fourier algebra with the
original Fourier algebra. -/
lemma map_boundedFourierSubalgebra :
    (boundedFourierSubalgebra (T := T)).map
      (BoundedContinuousFunction.toContinuousMapStarₐ ℂ) = fourierSubalgebra := by
  ext f
  rw [StarSubalgebra.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hg
  · intro hf
    refine ⟨BoundedContinuousFunction.mkOfCompact f, ?_, ?_⟩
    · exact hf
    · ext x
      rfl

/-- The bounded Fourier algebra separates points after forgetting boundedness. -/
lemma boundedFourierSubalgebra_separatesPoints :
    ((boundedFourierSubalgebra (T := T)).map
      (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)).SeparatesPoints := by
  rw [map_boundedFourierSubalgebra]
  exact fourierSubalgebra_separatesPoints

omit [Fact (0 < T)] in
/-- The constant Fourier character has integral one under every probability
measure. -/
lemma integral_fourier_zero {μ : Measure (AddCircle T)} [IsProbabilityMeasure μ] :
    (∫ x, fourier (T := T) 0 x ∂μ) = 1 := by
  simp

/-- **Unique invariance for an infinite-order circle translation.**  Every
probability measure preserved by the translation is normalized Haar measure. -/
theorem eq_haarAddCircle_of_measurePreserving {μ : Measure (AddCircle T)}
    [IsProbabilityMeasure μ] {a : AddCircle T} (ha : addOrderOf a = 0)
    (hμ : MeasurePreserving (a + ·) μ μ) :
    μ = AddCircle.haarAddCircle := by
  apply MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable
    (A := boundedFourierSubalgebra) boundedFourierSubalgebra_separatesPoints
  intro g hg
  change (BoundedContinuousFunction.toContinuousMapStarₐ ℂ) g ∈ fourierSubalgebra at hg
  apply integral_eq_of_mem_fourierSubalgebra (μ := μ) (ν := AddCircle.haarAddCircle) _ hg
  intro n
  by_cases hn : n = 0
  · subst n
    rw [integral_fourier_zero, integral_fourier_zero]
  · rw [integral_fourier_eq_zero ha hμ hn,
      integral_fourier_eq_zero ha (measurePreserving_add_left AddCircle.haarAddCircle a) hn]

end LargestTypicalDegrees
