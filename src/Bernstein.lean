/-
A variance-sensitive Bernstein bound for finite independent sums, obtained
from local mgf estimates.  The motivating estimate is proved explicitly for
centered Bernoulli variables with constant `2*p*(1-p)` on `|t| ≤ 1`.
-/
import Mathlib

open scoped BigOperators Topology NNReal
open Finset Filter MeasureTheory Real ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

/-- A quadratic upper bound for the exponential on the unit interval. -/
lemma exp_le_one_add_add_sq_of_norm_le_one {x : ℝ} (hx : ‖x‖ ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.norm_exp_sub_one_sub_id_le hx
  simp only [Real.norm_eq_abs, sq_abs] at h
  have h' : Real.exp x - 1 - x ≤ |Real.exp x - 1 - x| := le_abs_self _
  linarith

/-- The centered Bernoulli variable on `ℝ`. -/
noncomputable def centeredBernoulli (p : unitInterval) : ℝ → ℝ :=
  fun x => x - (p : ℝ)

@[simp] lemma mgf_centeredBernoulli (p : unitInterval) (t : ℝ) :
    mgf (centeredBernoulli p) (bernoulliMeasure 1 0 p) t =
      (p : ℝ) * Real.exp ((1 - (p : ℝ)) * t) +
        (1 - (p : ℝ)) * Real.exp (-(p : ℝ) * t) := by
  rw [mgf, integral_bernoulliMeasure]
  simp only [centeredBernoulli, smul_eq_mul]
  ring_nf

/-- Centered Bernoulli mgf bound for `0 ≤ t ≤ 1`. -/
lemma mgf_centeredBernoulli_le_of_nonneg (p : unitInterval) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mgf (centeredBernoulli p) (bernoulliMeasure 1 0 p) t ≤
      Real.exp (2 * (p : ℝ) * (1 - (p : ℝ)) * t ^ 2) := by
  have htNorm : ‖t‖ ≤ 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg ht0] using ht1
  have htNegNorm : ‖-t‖ ≤ 1 := by simpa using htNorm
  have he := exp_le_one_add_add_sq_of_norm_le_one htNorm
  have heNeg := exp_le_one_add_add_sq_of_norm_le_one htNegNorm
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  rw [mgf_centeredBernoulli]
  by_cases hp : (p : ℝ) ≤ 1 / 2
  · have he' : Real.exp ((1 - (p : ℝ)) * t) =
        Real.exp (-(p : ℝ) * t) * Real.exp t := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he']
    have hfactor : (p : ℝ) * (Real.exp (-(p : ℝ) * t) * Real.exp t) +
        (1 - (p : ℝ)) * Real.exp (-(p : ℝ) * t) =
        Real.exp (-(p : ℝ) * t) * ((1 - (p : ℝ)) + (p : ℝ) * Real.exp t) := by ring
    rw [hfactor]
    have hb : (1 - (p : ℝ)) + (p : ℝ) * Real.exp t ≤
        1 + (p : ℝ) * t + (p : ℝ) * t ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left he hp0
      nlinarith
    have he1 : 1 + (p : ℝ) * t + (p : ℝ) * t ^ 2 ≤
        Real.exp ((p : ℝ) * t + (p : ℝ) * t ^ 2) := by
      convert Real.add_one_le_exp ((p : ℝ) * t + (p : ℝ) * t ^ 2) using 1
      ring
    calc
      Real.exp (-(p : ℝ) * t) * ((1 - (p : ℝ)) + (p : ℝ) * Real.exp t) ≤
          Real.exp (-(p : ℝ) * t) * (1 + (p : ℝ) * t + (p : ℝ) * t ^ 2) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
      _ ≤ Real.exp (-(p : ℝ) * t) * Real.exp ((p : ℝ) * t + (p : ℝ) * t ^ 2) :=
        mul_le_mul_of_nonneg_left he1 (Real.exp_nonneg _)
      _ = Real.exp ((p : ℝ) * t ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (2 * (p : ℝ) * (1 - (p : ℝ)) * t ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hf : 0 ≤ (p : ℝ) * (1 - 2 * (p : ℝ)) * t ^ 2 :=
          mul_nonneg (mul_nonneg hp0 (by linarith)) (sq_nonneg t)
        nlinarith
  · have hp' : 1 / 2 < (p : ℝ) := lt_of_not_ge hp
    have he' : Real.exp (-(p : ℝ) * t) =
        Real.exp ((1 - (p : ℝ)) * t) * Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he']
    have hfactor : (p : ℝ) * Real.exp ((1 - (p : ℝ)) * t) +
        (1 - (p : ℝ)) * (Real.exp ((1 - (p : ℝ)) * t) * Real.exp (-t)) =
        Real.exp ((1 - (p : ℝ)) * t) *
          ((p : ℝ) + (1 - (p : ℝ)) * Real.exp (-t)) := by ring
    rw [hfactor]
    have hb : (p : ℝ) + (1 - (p : ℝ)) * Real.exp (-t) ≤
        1 - (1 - (p : ℝ)) * t + (1 - (p : ℝ)) * t ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left heNeg (sub_nonneg.mpr hp1)
      nlinarith
    have he1 : 1 - (1 - (p : ℝ)) * t + (1 - (p : ℝ)) * t ^ 2 ≤
        Real.exp (-(1 - (p : ℝ)) * t + (1 - (p : ℝ)) * t ^ 2) := by
      convert Real.add_one_le_exp
        (-(1 - (p : ℝ)) * t + (1 - (p : ℝ)) * t ^ 2) using 1
      ring
    calc
      Real.exp ((1 - (p : ℝ)) * t) * ((p : ℝ) + (1 - (p : ℝ)) * Real.exp (-t)) ≤
          Real.exp ((1 - (p : ℝ)) * t) *
            (1 - (1 - (p : ℝ)) * t + (1 - (p : ℝ)) * t ^ 2) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
      _ ≤ Real.exp ((1 - (p : ℝ)) * t) *
          Real.exp (-(1 - (p : ℝ)) * t + (1 - (p : ℝ)) * t ^ 2) :=
        mul_le_mul_of_nonneg_left he1 (Real.exp_nonneg _)
      _ = Real.exp ((1 - (p : ℝ)) * t ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (2 * (p : ℝ) * (1 - (p : ℝ)) * t ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hf : 0 ≤ (1 - (p : ℝ)) * (2 * (p : ℝ) - 1) * t ^ 2 :=
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (by linarith)) (sq_nonneg t)
        nlinarith

/-- Centered Bernoulli mgf bound on the whole unit interval. -/
theorem mgf_centeredBernoulli_le_of_norm_le_one (p : unitInterval) {t : ℝ}
    (ht : ‖t‖ ≤ 1) :
    mgf (centeredBernoulli p) (bernoulliMeasure 1 0 p) t ≤
      Real.exp (2 * (p : ℝ) * (1 - (p : ℝ)) * t ^ 2) := by
  by_cases ht0 : 0 ≤ t
  · exact mgf_centeredBernoulli_le_of_nonneg p ht0
      (by simpa [Real.norm_eq_abs, abs_of_nonneg ht0] using ht)
  · have htneg : t < 0 := lt_of_not_ge ht0
    let q : unitInterval := ⟨1 - (p : ℝ), by
      constructor
      · exact sub_nonneg.mpr p.2.2
      · linarith [p.2.1]⟩
    have ht' : -t ≤ 1 := by
      have habs : |t| ≤ 1 := by simpa only [Real.norm_eq_abs] using ht
      rw [abs_le] at habs
      linarith
    have hq := mgf_centeredBernoulli_le_of_nonneg q (t := -t) (by linarith) ht'
    rw [mgf_centeredBernoulli] at hq ⊢
    simp only [q] at hq
    convert hq using 1 <;> ring_nf

/-- **Variance-sensitive Bernstein bound from local mgf estimates.**  If
`mgf(X_i,t) ≤ exp(c_i*t²)` for `0 ≤ t ≤ 1/2`, then the centered sum has the
stated upper-tail bound with `C = ∑ c_i`. -/
theorem measureReal_sum_le_bernstein_of_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (c : ι → ℝ)
    (h_indep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hc : ∀ i, 0 ≤ c i)
    (h_int : ∀ i, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      Integrable (fun ω => Real.exp (t * X i ω)) μ)
    (hmgf : ∀ i, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      mgf (X i) μ t ≤ Real.exp (c i * t ^ 2))
    (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-ε ^ 2 / (4 * ((∑ i ∈ s, c i) + ε))) := by
  let C : ℝ := ∑ i ∈ s, c i
  let D : ℝ := C + ε
  have hC : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg (fun i hi => hc i)
  have hD0 : 0 ≤ D := add_nonneg hC hε
  by_cases hD : D = 0
  · have hε0 : ε = 0 := by
      have hC0 : C = 0 := by dsimp [D] at hD; linarith
      linarith
    have hle := measureReal_le_one (μ := μ) (s := {ω | ε ≤ ∑ i ∈ s, X i ω})
    convert hle using 1
    simp [hε0]
  · have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hD)
    let t : ℝ := ε / (2 * D)
    have ht0 : 0 ≤ t := div_nonneg hε (by positivity)
    have htHalf : t ≤ 1 / 2 := by
      dsimp [t]
      rw [div_le_iff₀ (by positivity : 0 < 2 * D)]
      dsimp [D]
      nlinarith
    have hIntSum : Integrable (fun ω => Real.exp (t * ∑ i ∈ s, X i ω)) μ := by
      have h := h_indep.integrable_exp_mul_sum (s := s) (fun i => hmeas i)
        (fun i hi => h_int i t ht0 htHalf)
      simpa only [Finset.sum_apply] using h
    have hmgfSum : mgf (fun ω => ∑ i ∈ s, X i ω) μ t ≤ Real.exp (C * t ^ 2) := by
      have hprod := h_indep.mgf_sum₀ (t := t) (fun i => (hmeas i).aemeasurable) s
      have hfun : mgf (fun ω => ∑ i ∈ s, X i ω) μ t =
          ∏ i ∈ s, mgf (X i) μ t := by
        rw [← Finset.sum_fn, hprod]
      rw [hfun]
      calc
        (∏ i ∈ s, mgf (X i) μ t) ≤ ∏ i ∈ s, Real.exp (c i * t ^ 2) := by
          exact Finset.prod_le_prod (fun i hi => mgf_nonneg)
            (fun i hi => hmgf i t ht0 htHalf)
        _ = Real.exp (∑ i ∈ s, c i * t ^ 2) := (Real.exp_sum s _).symm
        _ = Real.exp (C * t ^ 2) := by
          congr 1
          dsimp [C]
          rw [Finset.sum_mul]
    have hchern := measure_ge_le_exp_mul_mgf
      (X := fun ω => ∑ i ∈ s, X i ω) (μ := μ) ε ht0 hIntSum
    calc
      μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤
          Real.exp (-t * ε) * mgf (fun ω => ∑ i ∈ s, X i ω) μ t := hchern
      _ ≤ Real.exp (-t * ε) * Real.exp (C * t ^ 2) :=
        mul_le_mul_of_nonneg_left hmgfSum (Real.exp_nonneg _)
      _ = Real.exp (C * t ^ 2 - t * ε) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-ε ^ 2 / (4 * D)) := by
        apply Real.exp_le_exp.mpr
        have hid : C * t ^ 2 - t * ε =
            -(ε ^ 2 * (C + 2 * ε) / (4 * D ^ 2)) := by
          dsimp [t, D]
          field_simp [hDpos.ne']
          ring
        rw [hid]
        have hfrac : ε ^ 2 / (4 * D) ≤
            ε ^ 2 * (C + 2 * ε) / (4 * D ^ 2) := by
          rw [div_le_div_iff₀ (by positivity : 0 < 4 * D)
            (by positivity : 0 < 4 * D ^ 2)]
          dsimp [D]
          have hp : 0 ≤ 4 * (C + ε) * ε ^ 3 := by positivity
          nlinarith
        have hneg : -ε ^ 2 / (4 * D) = -(ε ^ 2 / (4 * D)) := by ring
        rw [hneg]
        exact neg_le_neg hfrac

/-- Two-sided Bernstein bound from local mgf estimates valid on
`|t| ≤ 1/2`. -/
theorem measureReal_abs_sum_le_bernstein_of_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (c : ι → ℝ)
    (h_indep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hc : ∀ i, 0 ≤ c i)
    (h_int : ∀ i, ∀ t : ℝ, ‖t‖ ≤ 1 / 2 →
      Integrable (fun ω => Real.exp (t * X i ω)) μ)
    (hmgf : ∀ i, ∀ t : ℝ, ‖t‖ ≤ 1 / 2 →
      mgf (X i) μ t ≤ Real.exp (c i * t ^ 2))
    (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-ε ^ 2 / (4 * ((∑ i ∈ s, c i) + ε))) := by
  have hpos_int : ∀ i, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      Integrable (fun ω => Real.exp (t * X i ω)) μ := by
    intro i t ht0 htHalf
    exact h_int i t (by simpa [Real.norm_eq_abs, abs_of_nonneg ht0] using htHalf)
  have hpos_mgf : ∀ i, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      mgf (X i) μ t ≤ Real.exp (c i * t ^ 2) := by
    intro i t ht0 htHalf
    exact hmgf i t (by simpa [Real.norm_eq_abs, abs_of_nonneg ht0] using htHalf)
  have hupper := measureReal_sum_le_bernstein_of_iIndepFun X c h_indep hmeas hc
    hpos_int hpos_mgf s hε
  let Y : ι → Ω → ℝ := fun i ω => -X i ω
  have hY : iIndepFun Y μ := by
    simpa only [Y, Function.comp_def] using
      h_indep.comp (fun i x => -x) (fun i => measurable_id.neg)
  have hYmeas : ∀ i, Measurable (Y i) := by
    intro i
    exact (hmeas i).neg
  have hYint : ∀ i, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      Integrable (fun ω => Real.exp (t * Y i ω)) μ := by
    intro i t ht0 htHalf
    have htNorm : ‖-t‖ ≤ 1 / 2 := by
      simpa only [norm_neg, Real.norm_eq_abs, abs_of_nonneg ht0] using htHalf
    have h := h_int i (-t) htNorm
    simpa only [Y, mul_neg, neg_mul] using h
  have hYmgf : ∀ i, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      mgf (Y i) μ t ≤ Real.exp (c i * t ^ 2) := by
    intro i t ht0 htHalf
    have htNorm : ‖-t‖ ≤ 1 / 2 := by
      simpa only [norm_neg, Real.norm_eq_abs, abs_of_nonneg ht0] using htHalf
    have h := hmgf i (-t) htNorm
    rw [show Y i = -(X i) by funext ω; rfl]
    simpa only [← mgf_neg, neg_sq] using h
  have hlower := measureReal_sum_le_bernstein_of_iIndepFun Y c hY hYmeas hc
    hYint hYmgf s hε
  have hset : {ω | ε ≤ |∑ i ∈ s, X i ω|} =
      {ω | ε ≤ ∑ i ∈ s, X i ω} ∪ {ω | ε ≤ ∑ i ∈ s, Y i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Y, Finset.sum_neg_distrib]
    constructor
    · intro h
      rcases le_total 0 (∑ i ∈ s, X i ω) with hnonneg | hnonpos
      · left
        rwa [abs_of_nonneg hnonneg] at h
      · right
        rwa [abs_of_nonpos hnonpos] at h
    · rintro (h | h)
      · exact h.trans (le_abs_self _)
      · exact h.trans (neg_le_abs _)
  rw [hset]
  calc
    μ.real ({ω | ε ≤ ∑ i ∈ s, X i ω} ∪ {ω | ε ≤ ∑ i ∈ s, Y i ω}) ≤
        μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} + μ.real {ω | ε ≤ ∑ i ∈ s, Y i ω} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (4 * ((∑ i ∈ s, c i) + ε))) +
        Real.exp (-ε ^ 2 / (4 * ((∑ i ∈ s, c i) + ε))) :=
      add_le_add hupper hlower
    _ = 2 * Real.exp (-ε ^ 2 / (4 * ((∑ i ∈ s, c i) + ε))) := by ring

/-- **Bernstein bound for independent Bernoulli-law variables.**  The
`IdentDistrib` hypotheses give the centered laws; no independence is lost by
centering, and the mgf coefficients sum to `2∑p_i(1-p_i)`. -/
theorem measureReal_abs_sum_sub_mean_le_bernstein_of_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (p : ι → unitInterval)
    (h_indep : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hdist : ∀ i, IdentDistrib (fun ω => X i ω - (p i : ℝ))
      (centeredBernoulli (p i)) μ (bernoulliMeasure 1 0 (p i)))
    (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(∑ i ∈ s, X i ω) - ∑ i ∈ s, (p i : ℝ)|} ≤
      2 * Real.exp (-ε ^ 2 /
        (4 * ((∑ i ∈ s, 2 * (p i : ℝ) * (1 - (p i : ℝ))) + ε))) := by
  let Z : ι → Ω → ℝ := fun i ω => X i ω - (p i : ℝ)
  let c : ι → ℝ := fun i => 2 * (p i : ℝ) * (1 - (p i : ℝ))
  have hZ : iIndepFun Z μ := by
    simpa only [Z, Function.comp_def] using
      h_indep.comp (fun i x => x - (p i : ℝ))
        (fun i => measurable_id.sub_const (p i : ℝ))
  have hZmeas : ∀ i, Measurable (Z i) := by
    intro i
    exact (hmeas i).sub_const (p i : ℝ)
  have hc : ∀ i, 0 ≤ c i := by
    intro i
    exact mul_nonneg (mul_nonneg (by norm_num) (p i).2.1)
      (sub_nonneg.mpr (p i).2.2)
  have hZint : ∀ i, ∀ t : ℝ, ‖t‖ ≤ 1 / 2 →
      Integrable (fun ω => Real.exp (t * Z i ω)) μ := by
    intro i t ht
    have hcomp := (hdist i).comp (measurable_id.const_mul t).exp
    have hcanon : Integrable (fun x => Real.exp (t * centeredBernoulli (p i) x))
        (bernoulliMeasure 1 0 (p i)) := integrable_bernoulliMeasure _ _ _ _
    have h := hcomp.integrable_iff.mpr hcanon
    simpa only [Z, Function.comp_def, centeredBernoulli, id_eq] using h
  have hZmgf : ∀ i, ∀ t : ℝ, ‖t‖ ≤ 1 / 2 →
      mgf (Z i) μ t ≤ Real.exp (c i * t ^ 2) := by
    intro i t ht
    have heq := mgf_congr_of_identDistrib (fun ω => X i ω - (p i : ℝ))
      (centeredBernoulli (p i)) (hdist i) t
    change mgf (fun ω => X i ω - (p i : ℝ)) μ t ≤ Real.exp (c i * t ^ 2)
    rw [heq]
    exact mgf_centeredBernoulli_le_of_norm_le_one (p i) (by linarith)
  have hmain := measureReal_abs_sum_le_bernstein_of_iIndepFun Z c hZ hZmeas hc
    hZint hZmgf s hε
  simpa only [Z, c, Finset.sum_sub_distrib] using hmain

end LargestTypicalDegrees.Concentration
