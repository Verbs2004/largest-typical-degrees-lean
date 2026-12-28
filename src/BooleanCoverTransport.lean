/-
Conditional zero/one covers give two-coordinate transport bounds, and nested
fiber mixtures give the corresponding fine-versus-coarse couplings.
-/
import NestedFiberMixture
import PMFStrassen

open scoped BigOperators ENNReal
open Set Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase10

open LargestTypicalDegrees.Concentration.Phase9

lemma pmfTransportBound_of_relation {α : Type*} [Fintype α] [DecidableEq α]
    {rel : α → α → Prop} {ν ρ : PMF α} {f : α → ℝ} {c : ℝ}
    (hc : PMFRelationCoupling rel ν ρ)
    (hf : ∀ x y, rel x y → |f x - f y| ≤ c) : PMFTransportBound ν ρ f c := by
  rcases hc with ⟨π, hfst, hsnd, hsupport⟩
  exact ⟨π, hfst, hsnd, fun z hz => hf z.1 z.2 (hsupport z hz)⟩

/-- Configurations agree away from one site. -/
def BoolOneStep {n : ℕ} (x y : Fin n → Bool) : Prop :=
  ∃ j, ∀ k, k ≠ j → x k = y k

/-- Two successive one-site changes. -/
def BoolTwoStep {n : ℕ} (x y : Fin n → Bool) : Prop :=
  ∃ z, BoolOneStep x z ∧ BoolOneStep z y

lemma abs_sub_le_two_of_boolTwoStep {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x y, BoolOneStep x y → |f x - f y| ≤ 1)
    {x y : Fin n → Bool} (hxy : BoolTwoStep x y) : |f x - f y| ≤ 2 := by
  rcases hxy with ⟨z, hxz, hzy⟩
  calc
    |f x - f y| ≤ |f x - f z| + |f z - f y| := abs_sub_le _ _ _
    _ ≤ 1 + 1 := add_le_add (hf x z hxz) (hf z y hzy)
    _ = 2 := by norm_num

/-- The full-configuration form of the SCP relation after revealing site `i`:
the revealed bit is zero/one, and on the other sites the zero law either
agrees with the one law or has exactly one additional occupied site. -/
def ConditionalZeroOneCover {n : ℕ} (i : Fin n) (x y : Fin n → Bool) : Prop :=
  x i = false ∧ y i = true ∧
    ((∀ k, k ≠ i → x k = y k) ∨
      ∃ j, j ≠ i ∧ x j = true ∧ y j = false ∧
        ∀ k, k ≠ i → k ≠ j → x k = y k)

lemma boolTwoStep_of_conditionalZeroOneCover {n : ℕ} {i : Fin n}
    {x y : Fin n → Bool} (h : ConditionalZeroOneCover i x y) : BoolTwoStep x y := by
  rcases h with ⟨hxi, hyi, hrest⟩
  let z := Function.update x i true
  refine ⟨z, ?_, ?_⟩
  · refine ⟨i, ?_⟩
    intro k hki
    simp [z, Function.update_of_ne, hki]
  · rcases hrest with heq | ⟨j, hji, hxj, hyj, hrest⟩
    · refine ⟨i, ?_⟩
      intro k hki
      simp [z, Function.update_of_ne, hki, heq k hki]
    · refine ⟨j, ?_⟩
      intro k hkj
      by_cases hki : k = i
      · subst k
        simp [z, hyi]
      · simp [z, Function.update_of_ne, hki, hrest k hki hkj]

lemma pmfTransportBound_of_conditionalZeroOneCover {n : ℕ} {i : Fin n}
    {ν ρ : PMF (Fin n → Bool)} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x y, BoolOneStep x y → |f x - f y| ≤ 1)
    (hc : PMFRelationCoupling (ConditionalZeroOneCover i) ν ρ) :
    PMFTransportBound ν ρ f 2 := by
  apply pmfTransportBound_of_relation hc
  intro x y hxy
  exact abs_sub_le_two_of_boolTwoStep hf (boolTwoStep_of_conditionalZeroOneCover hxy)

section NestedTransport

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]
variable (p : PMF α) (r : α → β) (s : α → γ) (g : γ → β)
variable (hr : r = g ∘ s) (x : β) (y₀ y₁ : γ)

local instance booleanCoverMeasurableSpaceAlpha : MeasurableSpace α := ⊤

include hr in
lemma pmfTransportBound_fiberPMF_zero (hg₀ : g y₀ = x) (hg₁ : g y₁ = x)
    (hy : y₀ ≠ y₁) (hex : ∀ a, r a = x → s a = y₀ ∨ s a = y₁)
    (h : ∃ a, r a = x ∧ a ∈ p.support) {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hπ : PMFTransportBound (fiberPMF p s y₀) (fiberPMF p s y₁) f c) :
    PMFTransportBound (fiberPMF p s y₀) (fiberPMF p r x) f c := by
  let w := fineFiberWeights p r s x y₀ y₁ h
  let hw := fineFiberWeights_add p r s g hr x y₀ y₁ hg₀ hg₁ hy hex h
  have hmix := fiberPMF_eq_twoPoint_mix p r s g hr x y₀ y₁ hg₀ hg₁ hy hex h
  have hleft := pmfTransportBound_mix_left w.1 w.2 hw hc hπ
  rw [← hmix] at hleft
  exact hleft

include hr in
lemma pmfTransportBound_fiberPMF_one (hg₀ : g y₀ = x) (hg₁ : g y₁ = x)
    (hy : y₀ ≠ y₁) (hex : ∀ a, r a = x → s a = y₀ ∨ s a = y₁)
    (h : ∃ a, r a = x ∧ a ∈ p.support) {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hπ : PMFTransportBound (fiberPMF p s y₀) (fiberPMF p s y₁) f c) :
    PMFTransportBound (fiberPMF p s y₁) (fiberPMF p r x) f c := by
  let w := fineFiberWeights p r s x y₀ y₁ h
  let hw := fineFiberWeights_add p r s g hr x y₀ y₁ hg₀ hg₁ hy hex h
  have hmix := fiberPMF_eq_twoPoint_mix p r s g hr x y₀ y₁ hg₀ hg₁ hy hex h
  have hright := pmfTransportBound_mix_right w.1 w.2 hw hc hπ
  rw [← hmix] at hright
  exact hright

lemma mixPMF_of_zero_right (w0 : ℝ≥0∞) (h : w0 + 0 = 1)
    (ν₀ ν₁ : PMF α) : mixPMF w0 0 h ν₀ ν₁ = ν₀ := by
  have hw0 : w0 = 1 := by simpa using h
  have hq : twoPointPMF w0 0 h = PMF.pure false := by
    apply PMF.ext
    intro b
    cases b <;> simp [twoPointPMF, PMF.pure_apply, hw0]
  simp [mixPMF, hq]

lemma mixPMF_of_zero_left (w1 : ℝ≥0∞) (h : 0 + w1 = 1)
    (ν₀ ν₁ : PMF α) : mixPMF 0 w1 h ν₀ ν₁ = ν₁ := by
  have hw1 : w1 = 1 := by simpa using h
  have hq : twoPointPMF 0 w1 h = PMF.pure true := by
    apply PMF.ext
    intro b
    cases b <;> simp [twoPointPMF, PMF.pure_apply, hw1]
  simp [mixPMF, hq]

lemma fineFiberWeights_snd_eq_zero
    (h : ∃ a, r a = x ∧ a ∈ p.support)
    (hempty : ¬ ∃ a, s a = y₁ ∧ a ∈ p.support) :
    (fineFiberWeights p r s x y₀ y₁ h).2 = 0 := by
  rw [fineFiberWeights_snd, PMF.toMeasure_apply_eq_zero_iff _ (by trivial)]
  apply Set.disjoint_left.mpr
  intro a haQ haF
  rw [fiberPMF_eq_filter h] at haQ
  exact hempty ⟨a, haF, (PMF.mem_support_filter_iff _).mp haQ |>.2⟩

lemma fineFiberWeights_fst_eq_zero
    (h : ∃ a, r a = x ∧ a ∈ p.support)
    (hempty : ¬ ∃ a, s a = y₀ ∧ a ∈ p.support) :
    (fineFiberWeights p r s x y₀ y₁ h).1 = 0 := by
  rw [fineFiberWeights_fst, PMF.toMeasure_apply_eq_zero_iff _ (by trivial)]
  apply Set.disjoint_left.mpr
  intro a haQ haF
  rw [fiberPMF_eq_filter h] at haQ
  exact hempty ⟨a, haF, (PMF.mem_support_filter_iff _).mp haQ |>.2⟩

include hr in
lemma pmfTransportBound_fiberPMF_zero_of_pos (hg₀ : g y₀ = x) (hg₁ : g y₁ = x)
    (hy : y₀ ≠ y₁) (hex : ∀ a, r a = x → s a = y₀ ∨ s a = y₁)
    (h₀ : ∃ a, s a = y₀ ∧ a ∈ p.support) {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hcover : ∀ (_h₀ : ∃ a, s a = y₀ ∧ a ∈ p.support)
      (_h₁ : ∃ a, s a = y₁ ∧ a ∈ p.support),
      PMFTransportBound (fiberPMF p s y₀) (fiberPMF p s y₁) f c) :
    PMFTransportBound (fiberPMF p s y₀) (fiberPMF p r x) f c := by
  obtain ⟨a, ha₀, hpa⟩ := h₀
  have h : ∃ b, r b = x ∧ b ∈ p.support := by
    refine ⟨a, ?_, hpa⟩
    rw [hr]
    change g (s a) = x
    rw [ha₀, hg₀]
  by_cases h₁ : ∃ b, s b = y₁ ∧ b ∈ p.support
  · exact pmfTransportBound_fiberPMF_zero p r s g hr x y₀ y₁ hg₀ hg₁ hy hex h hc
      (hcover ⟨a, ha₀, hpa⟩ h₁)
  · let w := fineFiberWeights p r s x y₀ y₁ h
    let hw := fineFiberWeights_add p r s g hr x y₀ y₁ hg₀ hg₁ hy hex h
    have hwzero : w.2 = 0 := fineFiberWeights_snd_eq_zero p r s x y₀ y₁ h h₁
    change w.1 + w.2 = 1 at hw
    have hmix : fiberPMF p r x =
        mixPMF w.1 w.2 hw (fiberPMF p s y₀) (fiberPMF p s y₁) :=
      fiberPMF_eq_twoPoint_mix p r s g hr x y₀ y₁ hg₀ hg₁ hy hex h
    have hw' : w.1 + 0 = 1 := by simpa only [hwzero] using hw
    have hmix0 : fiberPMF p r x =
        mixPMF w.1 0 hw' (fiberPMF p s y₀) (fiberPMF p s y₁) := by
      simpa only [hwzero] using hmix
    have heq : fiberPMF p r x = fiberPMF p s y₀ :=
      hmix0.trans (mixPMF_of_zero_right w.1 hw' _ _)
    rw [heq]
    exact pmfTransportBound_diag _ _ hc

include hr in
lemma pmfTransportBound_fiberPMF_one_of_pos (hg₀ : g y₀ = x) (hg₁ : g y₁ = x)
    (hy : y₀ ≠ y₁) (hex : ∀ a, r a = x → s a = y₀ ∨ s a = y₁)
    (h₁ : ∃ a, s a = y₁ ∧ a ∈ p.support) {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hcover : ∀ (_h₀ : ∃ a, s a = y₀ ∧ a ∈ p.support)
      (_h₁ : ∃ a, s a = y₁ ∧ a ∈ p.support),
      PMFTransportBound (fiberPMF p s y₀) (fiberPMF p s y₁) f c) :
    PMFTransportBound (fiberPMF p s y₁) (fiberPMF p r x) f c := by
  obtain ⟨a, ha₁, hpa⟩ := h₁
  have h : ∃ b, r b = x ∧ b ∈ p.support := by
    refine ⟨a, ?_, hpa⟩
    rw [hr]
    change g (s a) = x
    rw [ha₁, hg₁]
  by_cases h₀ : ∃ b, s b = y₀ ∧ b ∈ p.support
  · exact pmfTransportBound_fiberPMF_one p r s g hr x y₀ y₁ hg₀ hg₁ hy hex h hc
      (hcover h₀ ⟨a, ha₁, hpa⟩)
  · let w := fineFiberWeights p r s x y₀ y₁ h
    let hw := fineFiberWeights_add p r s g hr x y₀ y₁ hg₀ hg₁ hy hex h
    have hwzero : w.1 = 0 := fineFiberWeights_fst_eq_zero p r s x y₀ y₁ h h₀
    change w.1 + w.2 = 1 at hw
    have hmix : fiberPMF p r x =
        mixPMF w.1 w.2 hw (fiberPMF p s y₀) (fiberPMF p s y₁) :=
      fiberPMF_eq_twoPoint_mix p r s g hr x y₀ y₁ hg₀ hg₁ hy hex h
    have hw' : 0 + w.2 = 1 := by simpa only [hwzero] using hw
    have hmix0 : fiberPMF p r x =
        mixPMF 0 w.2 hw' (fiberPMF p s y₀) (fiberPMF p s y₁) := by
      simpa only [hwzero] using hmix
    have heq : fiberPMF p r x = fiberPMF p s y₁ :=
      hmix0.trans (mixPMF_of_zero_left w.2 hw' _ _)
    rw [heq]
    exact pmfTransportBound_diag _ _ hc

end NestedTransport

end LargestTypicalDegrees.Concentration.Phase10
