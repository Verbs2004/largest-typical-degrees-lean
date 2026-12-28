import SturmianFiberIdentification
import GeneralLocalHookCounts
import GeneralHookCompatibility

/-!
# Binary configurations and Sturmian laws

The compact configuration space is `ℤ → Fin 2`.  This file transports the
accepted uniqueness theorem from integer-valued configurations to that space.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise

namespace LargestTypicalDegrees

/-- The compact product space of bilateral binary configurations. -/
abbrev BinaryConfiguration := ℤ → Fin 2

/-- Inclusion of binary configurations into integer-valued configurations. -/
def binaryToEta (ω : BinaryConfiguration) : ℤ → ℤ := fun j => ((ω j : ℕ) : ℤ)

/-- The canonical binary representative of an integer configuration, choosing
`1` at every nonzero site. -/
def etaToBinary (η : ℤ → ℤ) : BinaryConfiguration := fun j => if η j = 0 then 0 else 1

@[simp] lemma etaToBinary_binaryToEta (ω : BinaryConfiguration) :
    etaToBinary (binaryToEta ω) = ω := by
  funext j
  have hv : (ω j).val = 0 ∨ (ω j).val = 1 := by omega
  rcases hv with hv | hv <;>
    simp [etaToBinary, binaryToEta, hv, Fin.ext_iff]

lemma etaToBinary_binaryToEta_of_binary {η : ℤ → ℤ}
    (hη : ∀ j, η j = 0 ∨ η j = 1) : etaToBinary (binaryToEta (etaToBinary η)) = etaToBinary η := by
  exact etaToBinary_binaryToEta _

lemma binaryToEta_etaToBinary_of_binary {η : ℤ → ℤ}
    (hη : ∀ j, η j = 0 ∨ η j = 1) : binaryToEta (etaToBinary η) = η := by
  funext j
  by_cases hj : η j = 0
  · simp [etaToBinary, binaryToEta, hj]
  · have hj1 : η j = 1 := (hη j).resolve_left hj
    simp [etaToBinary, binaryToEta, hj, hj1]

lemma measurable_binaryToEta : Measurable binaryToEta := by
  apply measurable_pi_lambda
  intro j
  exact (measurable_of_finite (fun v : Fin 2 => ((v : ℕ) : ℤ))).comp (measurable_pi_apply j)

lemma measurable_etaToBinary : Measurable etaToBinary := by
  apply measurable_pi_lambda
  intro j
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
    measurable_const measurable_const

lemma continuous_binaryToEta : Continuous binaryToEta := by
  apply continuous_pi
  intro j
  have hcast : Continuous (fun v : Fin 2 => ((v : ℕ) : ℤ)) := continuous_of_discreteTopology
  exact hcast.comp (continuous_apply j)

/-- The one-site shift on the compact binary configuration space. -/
def binaryShift (ω : BinaryConfiguration) : BinaryConfiguration := fun j => ω (j + 1)

/-- Translation of a binary configuration by an integer. -/
def binaryTranslate (a : ℤ) (ω : BinaryConfiguration) : BinaryConfiguration := fun j => ω (a + j)

lemma measurable_binaryShift : Measurable binaryShift := by
  apply measurable_pi_lambda
  intro j
  exact measurable_pi_apply (j + 1)

lemma continuous_binaryShift : Continuous binaryShift := by
  apply continuous_pi
  intro j
  exact continuous_apply (j + 1)

lemma continuous_binaryTranslate (a : ℤ) : Continuous (binaryTranslate a) := by
  apply continuous_pi
  intro j
  exact continuous_apply (a + j)

@[simp] lemma binaryToEta_shift (ω : BinaryConfiguration) :
    binaryToEta (binaryShift ω) = configurationShift (binaryToEta ω) := rfl

@[simp] lemma binaryToEta_translate (a : ℤ) (ω : BinaryConfiguration) :
    binaryToEta (binaryTranslate a ω) = translateConfiguration a (binaryToEta ω) := rfl

/-- The binary pullback of an interval two-value event. -/
def binaryTwoValueEvent (p : ℝ) (r : ℤ) (h : ℕ) : Set BinaryConfiguration :=
  binaryToEta ⁻¹' twoValueEvent p r h

lemma measurableSet_binaryTwoValueEvent (p : ℝ) (r : ℤ) (h : ℕ) :
    MeasurableSet (binaryTwoValueEvent p r h) :=
  measurableSet_twoValueEvent p r h |>.preimage measurable_binaryToEta

/-- The canonical Sturmian law on the compact binary configuration space. -/
noncomputable def sturmBinaryLaw (p : ℝ) : Measure BinaryConfiguration :=
  Measure.map etaToBinary (sturmLaw p)

instance (p : ℝ) : IsProbabilityMeasure (sturmBinaryLaw p) :=
  Measure.isProbabilityMeasure_map measurable_etaToBinary.aemeasurable

lemma mechanicalReal_eq_zero_or_one {p theta : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℤ) :
    mechanicalReal p theta j = 0 ∨ mechanicalReal p theta j = 1 := by
  rcases hp1.lt_or_eq with hplt | rfl
  · have h := floor_add_sub_floor_dichotomy (((j : ℝ) * p) + theta) p
    have hfloor : ⌊p⌋ = 0 := by
      rw [Int.floor_eq_iff]
      norm_num
      exact ⟨hp0, hplt⟩
    rw [hfloor] at h
    have harg : (((j + 1 : ℤ) : ℝ) * p + theta) = ((j : ℝ) * p + theta) + p := by
      push_cast
      ring
    simp only [mechanicalReal, harg, zero_add]
    exact h
  · exact Or.inr (congrFun (mechanicalReal_one theta) j)

lemma binaryToEta_sturmBinaryLaw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure.map binaryToEta (sturmBinaryLaw p) = sturmLaw p := by
  unfold sturmBinaryLaw
  rw [Measure.map_map measurable_binaryToEta measurable_etaToBinary]
  have hround : binaryToEta ∘ etaToBinary =ᵐ[sturmLaw p] id := by
    rw [sturmLaw]
    apply (ae_map_iff (measurable_sturmConfiguration p).aemeasurable
      (measurableSet_eq_fun (measurable_binaryToEta.comp measurable_etaToBinary) measurable_id)).2
    filter_upwards [] with θ
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact binaryToEta_etaToBinary_of_binary
      (mechanicalReal_eq_zero_or_one hp0 hp1)
  rw [Measure.map_congr hround, Measure.map_id]

/-- Uniqueness of Sturmian laws on the compact binary configuration space. -/
theorem eq_sturmBinaryLaw_of_twoValueEvents
    {μ : Measure BinaryConfiguration} [IsProbabilityMeasure μ] {p : ℝ}
    (hp : Irrational p) (hshift : MeasurePreserving binaryShift μ μ)
    (htwo : ∀ (r : ℤ) (h : ℕ), 0 < h → μ (binaryTwoValueEvent p r h) = 1) :
    μ = sturmBinaryLaw p := by
  letI : IsProbabilityMeasure (Measure.map binaryToEta μ) :=
    Measure.isProbabilityMeasure_map measurable_binaryToEta.aemeasurable
  have hmapshift : MeasurePreserving configurationShift
      (Measure.map binaryToEta μ) (Measure.map binaryToEta μ) := by
    refine ⟨measurable_configurationShift, ?_⟩
    rw [Measure.map_map measurable_configurationShift measurable_binaryToEta,
      show configurationShift ∘ binaryToEta = binaryToEta ∘ binaryShift from rfl,
      ← Measure.map_map measurable_binaryToEta measurable_binaryShift, hshift.map_eq]
  have hmaptwo : ∀ (r : ℤ) (h : ℕ), 0 < h →
      Measure.map binaryToEta μ (twoValueEvent p r h) = 1 := by
    intro r h hh
    rw [Measure.map_apply measurable_binaryToEta (measurableSet_twoValueEvent p r h)]
    exact htwo r h hh
  have heq : Measure.map binaryToEta μ = sturmLaw p :=
    eq_sturmLaw_of_twoValueEvents hp hmapshift hmaptwo
  have hmap := congrArg (Measure.map etaToBinary) heq
  rw [Measure.map_map measurable_etaToBinary measurable_binaryToEta] at hmap
  have hround : etaToBinary ∘ binaryToEta = id := by
    funext ω
    exact etaToBinary_binaryToEta ω
  rw [hround, Measure.map_id] at hmap
  exact hmap

end LargestTypicalDegrees
