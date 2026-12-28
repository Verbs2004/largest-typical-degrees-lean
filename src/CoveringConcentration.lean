/-
Concentration from explicit one-step conditional couplings.

This is the stochastic-covering half of the Pemantle--Peres argument.  The
analytic strong-Rayleigh implication (existence of these couplings) is not
asserted.  What is proved here is the full probabilistic passage from such
couplings to bounded Doob increments and Gaussian concentration.
-/
import BoundedMartingale

open scoped BigOperators Topology NNReal ENNReal
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

/-- A coupling transports a uniform bound on the difference of a functional
to the difference of its expectations. -/
theorem abs_integral_sub_integral_le_of_coupling
    {Ω : Type*} [MeasurableSpace Ω]
    {κ₁ κ₂ : Measure Ω} [IsProbabilityMeasure κ₁] [IsProbabilityMeasure κ₂]
    {π : Measure (Ω × Ω)} [IsProbabilityMeasure π]
    (hfst : π.map Prod.fst = κ₁) (hsnd : π.map Prod.snd = κ₂)
    {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    {r : ℝ} (hr : ∀ᵐ p ∂π, |f p.1 - f p.2| ≤ r) :
    |(∫ x, f x ∂κ₁) - ∫ x, f x ∂κ₂| ≤ r := by
  have hfint (ν : Measure Ω) [IsProbabilityMeasure ν] : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun x => by simpa using hB x)
  have hfm₁ : AEStronglyMeasurable f (π.map Prod.fst) := by
    rw [hfst]
    exact hf.aestronglyMeasurable
  have hfm₂ : AEStronglyMeasurable f (π.map Prod.snd) := by
    rw [hsnd]
    exact hf.aestronglyMeasurable
  have heq₁ : (∫ p, f p.1 ∂π) = ∫ x, f x ∂κ₁ := by
    calc
      (∫ p, f p.1 ∂π) = ∫ x, f x ∂(π.map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable hfm₁).symm
      _ = ∫ x, f x ∂κ₁ := by rw [hfst]
  have heq₂ : (∫ p, f p.2 ∂π) = ∫ x, f x ∂κ₂ := by
    calc
      (∫ p, f p.2 ∂π) = ∫ x, f x ∂(π.map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable hfm₂).symm
      _ = ∫ x, f x ∂κ₂ := by rw [hsnd]
  have hfint₁ : Integrable (fun p : Ω × Ω => f p.1) π :=
    Integrable.of_bound (hf.comp measurable_fst).aestronglyMeasurable B
      (ae_of_all _ fun p => by simpa using hB p.1)
  have hfint₂ : Integrable (fun p : Ω × Ω => f p.2) π :=
    Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable B
      (ae_of_all _ fun p => by simpa using hB p.2)
  have hdint : Integrable (fun p : Ω × Ω => f p.1 - f p.2) π := hfint₁.sub hfint₂
  have habs : Integrable (fun p : Ω × Ω => |f p.1 - f p.2|) π := hdint.abs
  calc
    |(∫ x, f x ∂κ₁) - ∫ x, f x ∂κ₂| = |∫ p, (f p.1 - f p.2) ∂π| := by
      rw [integral_sub hfint₁ hfint₂, heq₁, heq₂]
    _ ≤ ∫ p, |f p.1 - f p.2| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ _p : Ω × Ω, r ∂π := integral_mono_ae habs (integrable_const r) hr
    _ = r := by simp

/-- The conditional form of the stochastic-covering relation needed for a
Doob martingale.  At step `i+1`, the finer and coarser conditional laws must
allow a coupling on which `f` changes by at most `r`. -/
def OneStepConditionalCover {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : @Measure Ω mΩ) [IsFiniteMeasure μ] [StandardBorelSpace Ω]
    (ℱ : Filtration ℕ mΩ) (f : Ω → ℝ) (r : ℝ) : Prop :=
  ∀ i : ℕ, ∀ᵐ ω ∂(μ.trim (ℱ.le (i + 1))),
    ∃ π : Measure (Ω × Ω), IsProbabilityMeasure π ∧
      π.map Prod.fst = condExpKernel μ (ℱ (i + 1)) ω ∧
      π.map Prod.snd = condExpKernel μ (ℱ i) ω ∧
      ∀ᵐ p ∂π, |f p.1 - f p.2| ≤ r

end LargestTypicalDegrees.Concentration

namespace LargestTypicalDegrees.Concentration

/-- One-step conditional couplings bound the increments of the Doob
martingale almost surely. -/
theorem ae_abs_condExp_succ_sub_le_of_oneStepConditionalCover
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) {r : ℝ}
    (hcover : OneStepConditionalCover μ ℱ f r) (i : ℕ) :
    ∀ᵐ ω ∂μ, |(μ[f | ℱ (i + 1)]) ω - (μ[f | ℱ i]) ω| ≤ r := by
  have hfi : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable B
      (ae_of_all _ fun x => by simpa using hB x)
  have hnext := condExp_ae_eq_integral_condExpKernel (ℱ.le (i + 1)) hfi
  have hprev := condExp_ae_eq_integral_condExpKernel (ℱ.le i) hfi
  have hc := ae_of_ae_trim (ℱ.le (i + 1)) (hcover i)
  filter_upwards [hc, hnext, hprev] with ω hcω hn hp
  rcases hcω with ⟨π, hπ, hfst, hsnd, hr⟩
  let _ : IsProbabilityMeasure π := hπ
  rw [hn, hp]
  exact abs_integral_sub_integral_le_of_coupling hfst hsnd hf hB hr

/-- **Gaussian concentration from one-step conditional covering.**  This is
the probabilistic content of the homogeneous Pemantle--Peres argument, with
`n` revealed steps and Doob increments bounded by `r`. -/
theorem measureReal_abs_condExp_terminal_sub_initial_le_exp_of_cover
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) {r : ℝ} (hr : 0 ≤ r)
    (hcover : OneStepConditionalCover μ ℱ f r)
    (n : ℕ) (m : ℝ)
    (hinitial : μ[f | ℱ 0] =ᵐ[μ] fun _ => m)
    (hterminal : μ[f | ℱ n] =ᵐ[μ] f)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |f ω - m|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * r ^ 2 * n)) := by
  let M : ℕ → Ω → ℝ := fun i => μ[f | ℱ i]
  have hM : Martingale M ℱ μ := martingale_condExp f ℱ μ
  have hbound : ∀ i, ∀ᵐ ω ∂μ, |M (i + 1) ω - M i ω| ≤ r := by
    intro i
    exact ae_abs_condExp_succ_sub_le_of_oneStepConditionalCover hf hB hcover i
  have htail := measureReal_abs_martingale_sub_initial_le_exp hM hr hbound n hε
  have hset : {ω | ε ≤ |M n ω - M 0 ω|} =ᵐ[μ] {ω | ε ≤ |f ω - m|} := by
    filter_upwards [hinitial, hterminal] with ω h0 hn
    apply propext
    change (ε ≤ |M n ω - M 0 ω| ↔ ε ≤ |f ω - m|)
    dsimp only [M]
    rw [h0, hn]
  calc
    μ.real {ω | ε ≤ |f ω - m|} = μ.real {ω | ε ≤ |M n ω - M 0 ω|} :=
      measureReal_congr hset.symm
    _ ≤ 2 * Real.exp (-ε ^ 2 / (2 * r ^ 2 * n)) := htail

/-- The unit-Lipschitz stochastic-covering case: conditional configurations
change in at most two Hamming coordinates, hence the constant `8n`. -/
theorem measureReal_abs_condExp_terminal_sub_initial_le_exp_of_cover_two
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : Ω → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B)
    (hcover : OneStepConditionalCover μ ℱ f 2)
    (n : ℕ) (m : ℝ)
    (hinitial : μ[f | ℱ 0] =ᵐ[μ] fun _ => m)
    (hterminal : μ[f | ℱ n] =ᵐ[μ] f)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |f ω - m|} ≤
      2 * Real.exp (-ε ^ 2 / (8 * n)) := by
  have h := measureReal_abs_condExp_terminal_sub_initial_le_exp_of_cover
    hf hB (by norm_num : (0 : ℝ) ≤ 2) hcover n m hinitial hterminal hε
  have hden : (2 : ℝ) * (2 : ℝ) ^ 2 * (n : ℝ) = 8 * n := by ring
  rw [← hden]
  exact h

end LargestTypicalDegrees.Concentration
