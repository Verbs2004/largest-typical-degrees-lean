/-
Infinite-volume BOO determinantal configuration law on `(ℤ → Bool)`.

Finite Bessel-window laws form a consistent family by the embedding restriction
theorem.  Compactness of probability measures on the compact product space
produces a cluster point with exactly those finite-dimensional marginals.  This
constructs the infinite Bessel determinantal law; it does not identify that law
with Poissonized Plancherel measure.
-/
import BesselWindowLaw
import FiniteWindowEmbedding
import Mathlib.MeasureTheory.Measure.Prokhorov

open scoped BigOperators Matrix ENNReal Topology
open Finset MeasureTheory Filter Set

namespace LargestTypicalDegrees

open Concentration

/-- Embed a finite-window configuration into a two-sided Boolean configuration,
with no particles outside the window. -/
noncomputable def configurationToBool (I : Finset ℤ) (S : Finset I) : ℤ → Bool :=
  fun n => if h : n ∈ I then decide (⟨n, h⟩ ∈ S) else false

/-- The Boolean coordinates of a finite-window configuration. -/
noncomputable def configurationToLocalBool (I : Finset ℤ) (S : Finset I) : I → Bool :=
  fun i => decide (i ∈ S)

lemma measurable_configurationToBool (I : Finset ℤ) :
    Measurable (configurationToBool I) := Measurable.of_discrete

lemma measurable_configurationToLocalBool (I : Finset ℤ) :
    Measurable (configurationToLocalBool I) := Measurable.of_discrete

/-- Restriction of a Boolean configuration to a finite coordinate window. -/
def restrictBool (J : Finset ℤ) (f : ℤ → Bool) : J → Bool := J.restrict f

lemma continuous_restrictBool (J : Finset ℤ) : Continuous (restrictBool J) := by
  apply continuous_pi
  intro j
  exact continuous_apply j.1

lemma measurable_restrictBool (J : Finset ℤ) : Measurable (restrictBool J) :=
  (continuous_restrictBool J).measurable

/-- The finite-window Bessel law as a probability measure on the full Boolean
configuration space. -/
noncomputable def besselBooleanWindowMeasure (I : Finset ℤ) (x : ℝ) :
    ProbabilityMeasure (ℤ → Bool) :=
  ⟨((besselWindowPMF I x).map (configurationToBool I)).toMeasure, inferInstance⟩

/-- The finite-window Bessel law on just its local Boolean coordinates. -/
noncomputable def besselLocalBooleanWindowMeasure (I : Finset ℤ) (x : ℝ) :
    ProbabilityMeasure (I → Bool) :=
  ⟨((besselWindowPMF I x).map (configurationToLocalBool I)).toMeasure, inferInstance⟩

/-- Inclusion of nested finite integer windows. -/
def windowEmbedding {J I : Finset ℤ} (hJI : J ⊆ I) : J ↪ I where
  toFun j := ⟨j.1, hJI j.2⟩
  inj' a b hab := by
    apply Subtype.ext
    exact congrArg (fun x : I => x.1) hab

lemma restrictBool_configurationToBool {J I : Finset ℤ} (hJI : J ⊆ I) :
    restrictBool J ∘ configurationToBool I =
      configurationToLocalBool J ∘ restrictToEmbedding (windowEmbedding hJI) := by
  funext S j
  simp [restrictBool, configurationToBool, configurationToLocalBool,
    restrictToEmbedding, windowEmbedding, hJI j.2]
  rfl

/-- Nested finite-window Bessel measures have exactly the required coordinate
restriction. -/
theorem besselBooleanWindowMeasure_map_restrict {J I : Finset ℤ}
    (hJI : J ⊆ I) (x : ℝ) :
    (besselBooleanWindowMeasure I x).map (measurable_restrictBool J).aemeasurable =
      besselLocalBooleanWindowMeasure J x := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (restrictBool J)
      ((besselWindowPMF I x).map (configurationToBool I)).toMeasure =
    ((besselWindowPMF J x).map (configurationToLocalBool J)).toMeasure
  rw [← PMF.toMeasure_map _ _ (measurable_configurationToBool I),
    Measure.map_map (measurable_restrictBool J) (measurable_configurationToBool I),
    PMF.toMeasure_map _ _ ((measurable_restrictBool J).comp
      (measurable_configurationToBool I))]
  congr 1
  rw [restrictBool_configurationToBool hJI, ← PMF.map_comp]
  have h := contractionPMF_restrictToEmbedding (besselWindowKernel I x)
    (besselWindowKernel_posSemidef I x) (one_sub_besselWindowKernel_posSemidef I x)
    (windowEmbedding hJI)
  change (besselWindowPMF I x).map (restrictToEmbedding (windowEmbedding hJI)) =
    besselWindowPMF J x at h
  rw [h]

lemma restrict₂_configurationToLocalBool {J I : Finset ℤ} (hJI : J ⊆ I) :
    (Finset.restrict₂ (π := fun _ => Bool) hJI : (I → Bool) → (J → Bool)) ∘ configurationToLocalBool I =
      configurationToLocalBool J ∘ restrictToEmbedding (windowEmbedding hJI) := by
  funext S j
  simp [configurationToLocalBool, restrictToEmbedding, windowEmbedding]
  rfl

/-- Projective compatibility of the local Boolean Bessel-window laws. -/
theorem besselLocalBooleanWindowMeasure_map_restrict₂ {J I : Finset ℤ}
    (hJI : J ⊆ I) (x : ℝ) :
    (besselLocalBooleanWindowMeasure I x).map
      (Measurable.of_discrete : Measurable
        (Finset.restrict₂ (π := fun _ => Bool) hJI : (I → Bool) → (J → Bool))).aemeasurable =
        besselLocalBooleanWindowMeasure J x := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (Finset.restrict₂ (π := fun _ => Bool) hJI : (I → Bool) → (J → Bool))
      ((besselWindowPMF I x).map (configurationToLocalBool I)).toMeasure =
    ((besselWindowPMF J x).map (configurationToLocalBool J)).toMeasure
  rw [← PMF.toMeasure_map _ _ (measurable_configurationToLocalBool I),
    Measure.map_map Measurable.of_discrete (measurable_configurationToLocalBool I),
    PMF.toMeasure_map _ _ (Measurable.of_discrete.comp
      (measurable_configurationToLocalBool I))]
  congr 1
  rw [restrict₂_configurationToLocalBool hJI, ← PMF.map_comp]
  have h := contractionPMF_restrictToEmbedding (besselWindowKernel I x)
    (besselWindowKernel_posSemidef I x) (one_sub_besselWindowKernel_posSemidef I x)
    (windowEmbedding hJI)
  change (besselWindowPMF I x).map (restrictToEmbedding (windowEmbedding hJI)) =
    besselWindowPMF J x at h
  rw [h]

/-- **Existence of the infinite-volume Bessel determinantal law.**  Every finite
coordinate restriction is exactly the corresponding finite Bessel-window law. -/
theorem exists_besselInfiniteVolumeMeasure (x : ℝ) :
    ∃ ν : ProbabilityMeasure (ℤ → Bool), ∀ J : Finset ℤ,
      ν.map (measurable_restrictBool J).aemeasurable = besselLocalBooleanWindowMeasure J x := by
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter (Finset ℤ))
  let V := U.map (fun I : Finset ℤ => besselBooleanWindowMeasure I x)
  obtain ⟨ν, hνmem, hν⟩ := isCompact_univ.ultrafilter_le_nhds' V Filter.univ_mem
  have hlim : Tendsto (fun I : Finset ℤ => besselBooleanWindowMeasure I x)
      (U : Filter (Finset ℤ)) (nhds ν) := by
    change Filter.map (fun I : Finset ℤ => besselBooleanWindowMeasure I x)
      (U : Filter (Finset ℤ)) ≤ nhds ν
    simpa [V] using hν
  refine ⟨ν, fun J => ?_⟩
  have hcoord := (ProbabilityMeasure.continuous_map (continuous_restrictBool J)).tendsto ν
  have hlimJ := hcoord.comp hlim
  have htop : ∀ᶠ I in atTop, J ⊆ I :=
    eventually_atTop.mpr ⟨J, fun I hJI => hJI⟩
  have hev : (fun I : Finset ℤ =>
      (besselBooleanWindowMeasure I x).map (measurable_restrictBool J).aemeasurable) =ᶠ[U]
      (fun _ => besselLocalBooleanWindowMeasure J x) := by
    filter_upwards [hU htop] with I hJI
    exact besselBooleanWindowMeasure_map_restrict hJI x
  exact tendsto_nhds_unique (hlimJ.congr' hev) tendsto_const_nhds

/-- A canonical infinite-volume Bessel law obtained by compactness. -/
noncomputable def besselInfiniteVolumeMeasure (x : ℝ) : ProbabilityMeasure (ℤ → Bool) :=
  Classical.choose (exists_besselInfiniteVolumeMeasure x)

/-- Every finite-dimensional marginal of the canonical infinite law is the
actual Bessel-window determinantal law. -/
theorem besselInfiniteVolumeMeasure_map_restrict (x : ℝ) (J : Finset ℤ) :
    (besselInfiniteVolumeMeasure x).map (measurable_restrictBool J).aemeasurable =
      besselLocalBooleanWindowMeasure J x :=
  Classical.choose_spec (exists_besselInfiniteVolumeMeasure x) J

/-- The finite-dimensional Bessel laws as an ordinary measure family. -/
noncomputable def besselFiniteDimensionalLaws (x : ℝ) (J : Finset ℤ) : Measure (J → Bool) :=
  (besselLocalBooleanWindowMeasure J x).toMeasure

instance (x : ℝ) (J : Finset ℤ) : IsProbabilityMeasure (besselFiniteDimensionalLaws x J) := by
  unfold besselFiniteDimensionalLaws
  infer_instance

lemma isProjectiveMeasureFamily_besselFiniteDimensionalLaws (x : ℝ) :
    IsProjectiveMeasureFamily (α := fun _ : ℤ => Bool) (besselFiniteDimensionalLaws x) := by
  intro I J hJI
  exact congrArg ProbabilityMeasure.toMeasure
    (besselLocalBooleanWindowMeasure_map_restrict₂ hJI x).symm

/-- The constructed law is a projective limit in the standard Mathlib sense. -/
theorem isProjectiveLimit_besselInfiniteVolumeMeasure (x : ℝ) :
    IsProjectiveLimit (α := fun _ : ℤ => Bool) (besselInfiniteVolumeMeasure x).toMeasure
      (besselFiniteDimensionalLaws x) := by
  intro J
  exact congrArg ProbabilityMeasure.toMeasure
    (besselInfiniteVolumeMeasure_map_restrict x J)

/-- Uniqueness of the infinite-volume Bessel law from its finite-dimensional
marginals. -/
theorem measure_eq_besselInfiniteVolumeMeasure_of_isProjectiveLimit (x : ℝ)
    {ν : Measure (ℤ → Bool)}
    (hν : IsProjectiveLimit (α := fun _ : ℤ => Bool) ν (besselFiniteDimensionalLaws x)) :
    ν = (besselInfiniteVolumeMeasure x).toMeasure :=
  (isProjectiveLimit_besselInfiniteVolumeMeasure x).unique hν |>.symm

end LargestTypicalDegrees
