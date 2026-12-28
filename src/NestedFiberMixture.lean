/-
A coarse finite fiber law as a two-point mixture of nested fine fiber laws.
-/
import PMFTransportMixture

open scoped BigOperators ENNReal
open Set Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase10

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

local instance nestedMeasurableSpaceAlpha : MeasurableSpace α := ⊤
local instance nestedMeasurableSpaceBeta : MeasurableSpace β := ⊤
local instance nestedMeasurableSpaceGamma : MeasurableSpace γ := ⊤

lemma mixPMF_toMeasure_apply (w0 w1 : ℝ≥0∞) (h : w0 + w1 = 1)
    (ν₀ ν₁ : PMF α) (t : Set α) :
    (mixPMF w0 w1 h ν₀ ν₁).toMeasure t =
      w1 * ν₁.toMeasure t + w0 * ν₀.toMeasure t := by
  rw [mixPMF, PMF.toMeasure_bind_apply _ _ _ (by trivial),
    tsum_fintype, Fintype.sum_bool]
  rfl

section Nested

variable (p : PMF α) (r : α → β) (s : α → γ) (g : γ → β)
variable (hr : r = g ∘ s) (x : β) (y₀ y₁ : γ)

/-- The coarse-fiber masses of the two fine events. -/
noncomputable def fineFiberWeights (h : ∃ a, r a = x ∧ a ∈ p.support) : ℝ≥0∞ × ℝ≥0∞ :=
  ((fiberPMF p r x).toMeasure {a | s a = y₀},
    (fiberPMF p r x).toMeasure {a | s a = y₁})

lemma fineFiberWeights_fst (h : ∃ a, r a = x ∧ a ∈ p.support) :
    (fineFiberWeights p r s x y₀ y₁ h).1 =
      (fiberPMF p r x).toMeasure {a | s a = y₀} := rfl

lemma fineFiberWeights_snd (h : ∃ a, r a = x ∧ a ∈ p.support) :
    (fineFiberWeights p r s x y₀ y₁ h).2 =
      (fiberPMF p r x).toMeasure {a | s a = y₁} := rfl

include hr in
lemma fineFiberWeights_add (hg₀ : g y₀ = x) (hg₁ : g y₁ = x)
    (hy : y₀ ≠ y₁)
    (hex : ∀ a, r a = x → s a = y₀ ∨ s a = y₁)
    (h : ∃ a, r a = x ∧ a ∈ p.support) :
    (fineFiberWeights p r s x y₀ y₁ h).1 +
      (fineFiberWeights p r s x y₀ y₁ h).2 = 1 := by
  classical
  let Q := fiberPMF p r x
  have hsub₀ : {a | s a = y₀} ⊆ {a | r a = x} := by
    intro a ha
    rw [hr]
    change g (s a) = x
    rw [ha, hg₀]
  have hsub₁ : {a | s a = y₁} ⊆ {a | r a = x} := by
    intro a ha
    rw [hr]
    change g (s a) = x
    rw [ha, hg₁]
  have hdisj : Disjoint {a | s a = y₀} {a | s a = y₁} := by
    apply Set.disjoint_left.mpr
    intro a ha₀ ha₁
    exact hy (ha₀.symm.trans ha₁)
  have hunion : {a | s a = y₀} ∪ {a | s a = y₁} = {a | r a = x} := by
    ext a
    constructor
    · intro ha
      rcases ha with ha | ha
      · exact hsub₀ ha
      · exact hsub₁ ha
    · exact hex a
  have hQE : Q.toMeasure {a | r a = x} = 1 := by
    apply (PMF.toMeasure_apply_eq_one_iff Q (by trivial)).mpr
    intro a ha
    rw [show Q = p.filter {a | r a = x} (by
      obtain ⟨b, hb, hpb⟩ := h
      exact ⟨b, hb, hpb⟩) from fiberPMF_eq_filter h] at ha
    exact (PMF.mem_support_filter_iff _).mp ha |>.1
  change Q.toMeasure {a | s a = y₀} + Q.toMeasure {a | s a = y₁} = 1
  rw [← MeasureTheory.measure_union hdisj (by trivial), hunion, hQE]

include hr in
lemma fineFiberWeight_mul_fiberPMF_toMeasure (hg : g y₀ = x)
    (h : ∃ a, r a = x ∧ a ∈ p.support) (t : Set α) :
    (fineFiberWeights p r s x y₀ y₁ h).1 * (fiberPMF p s y₀).toMeasure t =
      (fiberPMF p r x).toMeasure (t ∩ {a | s a = y₀}) := by
  classical
  have hsub : {a | s a = y₀} ⊆ {a | r a = x} := by
    intro a ha
    rw [hr]
    change g (s a) = x
    rw [ha, hg]
  have hFE : {a | s a = y₀} ∩ {a | r a = x} = {a | s a = y₀} :=
    Set.inter_eq_self_of_subset_left hsub
  have hw : (fineFiberWeights p r s x y₀ y₁ h).1 =
      p.toMeasure {a | s a = y₀} * (p.toMeasure {a | r a = x})⁻¹ := by
    rw [fineFiberWeights_fst, fiberPMF_eq_filter h,
      toMeasure_filter_apply, hFE]
  rw [hw]
  calc
    p.toMeasure {a | s a = y₀} * (p.toMeasure {a | r a = x})⁻¹ *
        (fiberPMF p s y₀).toMeasure t =
        (p.toMeasure {a | s a = y₀} * (fiberPMF p s y₀).toMeasure t) *
          (p.toMeasure {a | r a = x})⁻¹ := by ac_rfl
    _ = p.toMeasure (t ∩ {a | s a = y₀}) * (p.toMeasure {a | r a = x})⁻¹ := by
      rw [fiberMass_mul_fiberPMF_toMeasure]
    _ = (fiberPMF p r x).toMeasure (t ∩ {a | s a = y₀}) := by
      rw [fiberPMF_eq_filter h, toMeasure_filter_apply, Set.inter_assoc, hFE]

include hr in
lemma fineFiberWeight_mul_fiberPMF_toMeasure_snd (hg : g y₁ = x)
    (h : ∃ a, r a = x ∧ a ∈ p.support) (t : Set α) :
    (fineFiberWeights p r s x y₀ y₁ h).2 * (fiberPMF p s y₁).toMeasure t =
      (fiberPMF p r x).toMeasure (t ∩ {a | s a = y₁}) := by
  let y := y₁
  let w := fineFiberWeights p r s x y₁ y₀ h
  have hweights : w.1 = (fineFiberWeights p r s x y₀ y₁ h).2 := rfl
  rw [← hweights]
  exact fineFiberWeight_mul_fiberPMF_toMeasure p r s g hr x y₁ y₀ hg h t

include hr in
/-- **Two-step fiber disintegration.**  The coarse fiber law is exactly the
mass-weighted mixture of the two fine fiber laws. -/
theorem fiberPMF_eq_twoPoint_mix (hg₀ : g y₀ = x) (hg₁ : g y₁ = x)
    (hy : y₀ ≠ y₁)
    (hex : ∀ a, r a = x → s a = y₀ ∨ s a = y₁)
    (h : ∃ a, r a = x ∧ a ∈ p.support) :
    fiberPMF p r x =
      let w := fineFiberWeights p r s x y₀ y₁ h
      mixPMF w.1 w.2 (fineFiberWeights_add p r s g hr x y₀ y₁ hg₀ hg₁ hy hex h)
        (fiberPMF p s y₀) (fiberPMF p s y₁) := by
  classical
  let w := fineFiberWeights p r s x y₀ y₁ h
  let hw := fineFiberWeights_add p r s g hr x y₀ y₁ hg₀ hg₁ hy hex h
  apply PMF.toMeasure_injective
  ext t ht
  rw [mixPMF_toMeasure_apply]
  change (fiberPMF p r x).toMeasure t =
    w.2 * (fiberPMF p s y₁).toMeasure t + w.1 * (fiberPMF p s y₀).toMeasure t
  rw [fineFiberWeight_mul_fiberPMF_toMeasure_snd p r s g hr x y₀ y₁ hg₁ h,
    fineFiberWeight_mul_fiberPMF_toMeasure p r s g hr x y₀ y₁ hg₀ h]
  have hsub₀ : {a | s a = y₀} ⊆ {a | r a = x} := by
    intro a ha
    rw [hr]
    change g (s a) = x
    rw [ha, hg₀]
  have hsub₁ : {a | s a = y₁} ⊆ {a | r a = x} := by
    intro a ha
    rw [hr]
    change g (s a) = x
    rw [ha, hg₁]
  have hdisj : Disjoint (t ∩ {a | s a = y₁}) (t ∩ {a | s a = y₀}) := by
    apply Set.disjoint_left.mpr
    intro a ha₁ ha₀
    exact hy (ha₀.2.symm.trans ha₁.2)
  rw [← MeasureTheory.measure_union hdisj (by trivial)]
  have hunion : (t ∩ {a | s a = y₁}) ∪ (t ∩ {a | s a = y₀}) =
      t ∩ {a | r a = x} := by
    ext a
    constructor
    · intro ha
      rcases ha with ha | ha
      · exact ⟨ha.1, hsub₁ ha.2⟩
      · exact ⟨ha.1, hsub₀ ha.2⟩
    · intro ha
      rcases hex a ha.2 with hya | hya
      · exact Or.inr ⟨ha.1, hya⟩
      · exact Or.inl ⟨ha.1, hya⟩
  rw [hunion]
  apply PMF.toMeasure_apply_eq_of_inter_support_eq
  · trivial
  · trivial
  · have hsupp : (fiberPMF p r x).support ⊆ {a | r a = x} := by
      intro a ha
      rw [fiberPMF_eq_filter h] at ha
      exact (PMF.mem_support_filter_iff _).mp ha |>.1
    ext a
    constructor
    · rintro ⟨hat, hpa⟩
      exact ⟨⟨hat, hsupp hpa⟩, hpa⟩
    · rintro ⟨⟨hat, _har⟩, hpa⟩
      exact ⟨hat, hpa⟩

end Nested

end LargestTypicalDegrees.Concentration.Phase10
