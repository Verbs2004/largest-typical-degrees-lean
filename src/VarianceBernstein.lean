/-
Variance-sensitive Bernstein concentration for finite independent families of
unit-interval random variables.  This complements the range-only Hoeffding
bound in `BoundedConcentration`: the exponential loss is governed by the sum
of the variances, as required for determinantal interval counts.
-/
import Mathlib

open scoped BigOperators Topology ENNReal
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

/-- A quadratic majorant for the exponential on `[-1,1]`, with constant one. -/
lemma exp_le_one_add_add_sq_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hx
  have h' : Real.exp x - 1 - x ≤ x ^ 2 :=
    (le_abs_self (Real.exp x - 1 - x)).trans h
  linarith

/-- The centered mgf of a unit-interval random variable is bounded by its
variance, for tilts of absolute value at most one. -/
lemma mgf_centered_le_exp_variance_mul_sq_of_mem_unitInterval
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : |t| ≤ 1) :
    mgf (fun ω => X ω - μ[X]) μ t ≤
      Real.exp (t ^ 2 * variance X μ) := by
  let m : ℝ := μ[X]
  let Y : Ω → ℝ := fun ω => X ω - m
  have hIntX : Integrable X μ := Integrable.of_mem_Icc 0 1 hX hb
  have hY : AEMeasurable Y μ := hX.sub_const m
  have hbY : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [hb] with ω hω
    have hm : m ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact integral_nonneg_of_ae (hb.mono fun ω h => h.1)
      · have := integral_mono_ae hIntX (integrable_const 1) (hb.mono fun ω h => h.2)
        simpa using this
    dsimp [Y]
    exact ⟨by linarith [hω.1, hm.2], by linarith [hω.2, hm.1]⟩
  have hIntY : Integrable Y μ := hIntX.sub (integrable_const m)
  have hIntYsq : Integrable (fun ω => (Y ω) ^ 2) μ := by
    apply Integrable.of_mem_Icc 0 1 (hY.pow_const 2)
    filter_upwards [hbY] with ω hω
    have ha : |Y ω| ≤ 1 := abs_le.mpr hω
    exact ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).2 ha⟩
  have hIntExp : Integrable (fun ω => Real.exp (t * Y ω)) μ :=
    integrable_exp_mul_of_mem_Icc hY hbY
  have hIntT : Integrable (fun ω => t * Y ω) μ := hIntY.const_mul t
  have hIntTsq : Integrable (fun ω => (t * Y ω) ^ 2) μ := by
    simpa only [mul_pow] using hIntYsq.const_mul (t ^ 2)
  have hIntMajor : Integrable (fun ω => 1 + t * Y ω + (t * Y ω) ^ 2) μ :=
    (integrable_const 1).add hIntT |>.add hIntTsq
  have hmean : ∫ ω, Y ω ∂μ = 0 := by
    dsimp [Y, m]
    rw [integral_sub hIntX (integrable_const _)]
    simp
  have hvar : variance X μ = ∫ ω, (Y ω) ^ 2 ∂μ := by
    simpa only [Y, m] using variance_eq_integral hX
  have hmain : mgf Y μ t ≤ 1 + t ^ 2 * variance X μ := by
    calc
      mgf Y μ t ≤ ∫ ω, (1 + t * Y ω + (t * Y ω) ^ 2) ∂μ := by
        apply integral_mono_ae hIntExp hIntMajor
        filter_upwards [hbY] with ω hω
        have haY : |Y ω| ≤ 1 := abs_le.mpr hω
        have ha : |t * Y ω| ≤ 1 := by
          rw [abs_mul]
          calc
            |t| * |Y ω| ≤ 1 * 1 := mul_le_mul ht haY (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        exact exp_le_one_add_add_sq_of_abs_le_one ha
      _ = 1 + t ^ 2 * variance X μ := by
        rw [show (∫ ω, (1 + t * Y ω + (t * Y ω) ^ 2) ∂μ) =
            (∫ ω, (1 + t * Y ω) ∂μ) + ∫ ω, (t * Y ω) ^ 2 ∂μ from
          integral_add ((integrable_const 1).add hIntT) hIntTsq]
        rw [show (∫ ω, (1 + t * Y ω) ∂μ) =
            (∫ _ω : Ω, (1 : ℝ) ∂μ) + ∫ ω, t * Y ω ∂μ from
          integral_add (integrable_const 1) hIntT]
        rw [integral_const, integral_const_mul, hmean, hvar]
        simp only [smul_eq_mul, probReal_univ, one_mul, mul_zero, add_zero]
        rw [show (∫ ω, (t * Y ω) ^ 2 ∂μ) =
            t ^ 2 * ∫ ω, (Y ω) ^ 2 ∂μ by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with ω
          ring]
  exact hmain.trans (by
    have h := Real.add_one_le_exp (t ^ 2 * variance X μ)
    linarith)

/-- Variance bound for the mgf of a sum of independent centered
unit-interval variables. -/
lemma mgf_sum_centered_le_exp_variance_sum_mul_sq
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (h_indep : iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset ι) {t : ℝ} (ht : |t| ≤ 1) :
    mgf (fun ω => ∑ i ∈ s, (X i ω - ∫ ω, X i ω ∂μ)) μ t ≤
      Real.exp (t ^ 2 * ∑ i ∈ s, variance (X i) μ) := by
  let Y : ι → Ω → ℝ := fun i ω => X i ω - ∫ ω, X i ω ∂μ
  have hY : ∀ i, AEMeasurable (Y i) μ := fun i => (hmeas i).sub_const _
  have h_indepY : iIndepFun Y μ := by
    simpa only [Y, Function.comp_def] using
      h_indep.comp (fun i x => x - ∫ ω, X i ω ∂μ)
        (fun i => measurable_id.sub_const _)
  calc
    mgf (fun ω => ∑ i ∈ s, (X i ω - ∫ ω, X i ω ∂μ)) μ t =
        ∏ i ∈ s, mgf (Y i) μ t := by
      have hfun : (fun ω => ∑ i ∈ s, (X i ω - ∫ ω, X i ω ∂μ)) =
          ∑ i ∈ s, Y i := by
        ext ω
        simp only [Finset.sum_apply, Y]
      rw [hfun]
      exact h_indepY.mgf_sum₀ (t := t) hY s
    _ ≤ ∏ i ∈ s, Real.exp (t ^ 2 * variance (X i) μ) := by
      apply Finset.prod_le_prod (fun i _ => mgf_nonneg)
      intro i _
      exact mgf_centered_le_exp_variance_mul_sq_of_mem_unitInterval
        (hmeas i) (hb i) ht
    _ = Real.exp (∑ i ∈ s, t ^ 2 * variance (X i) μ) := by
      rw [Real.exp_sum]
    _ = Real.exp (t ^ 2 * ∑ i ∈ s, variance (X i) μ) := by
      rw [Finset.mul_sum]

/-- Chernoff bound at a prescribed tilt, with the variance sum rather than
the number of summands in the exponent. -/
lemma measureReal_sum_centered_le_exp_of_tilt
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (h_indep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset ι) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : |t| ≤ 1) (ε : ℝ) :
    μ.real {ω | ε ≤ ∑ i ∈ s, (X i ω - ∫ ω, X i ω ∂μ)} ≤
      Real.exp (-t * ε + t ^ 2 * ∑ i ∈ s, variance (X i) μ) := by
  let Y : ι → Ω → ℝ := fun i ω => X i ω - ∫ ω, X i ω ∂μ
  have hY : ∀ i, Measurable (Y i) := fun i => (hmeas i).sub_const _
  have h_indepY : iIndepFun Y μ := by
    simpa only [Y, Function.comp_def] using
      h_indep.comp (fun i x => x - ∫ ω, X i ω ∂μ)
        (fun i => measurable_id.sub_const _)
  have hbY : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈
      Set.Icc (-(∫ ω, X i ω ∂μ)) (1 - ∫ ω, X i ω ∂μ) := by
    intro i
    filter_upwards [hb i] with ω hω
    exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
  have hIntEach : ∀ i ∈ s, Integrable (fun ω => Real.exp (t * Y i ω)) μ := by
    intro i _
    exact integrable_exp_mul_of_mem_Icc (hY i).aemeasurable (hbY i)
  have hIntSum : Integrable
      (fun ω => Real.exp (t * ∑ i ∈ s, (X i ω - ∫ ω, X i ω ∂μ))) μ := by
    simpa only [Y, Finset.sum_apply] using
      h_indepY.integrable_exp_mul_sum hY hIntEach
  calc
    μ.real {ω | ε ≤ ∑ i ∈ s, (X i ω - ∫ ω, X i ω ∂μ)} ≤
        Real.exp (-t * ε) *
          mgf (fun ω => ∑ i ∈ s, (X i ω - ∫ ω, X i ω ∂μ)) μ t :=
      measure_ge_le_exp_mul_mgf ε ht₀ hIntSum
    _ ≤ Real.exp (-t * ε) *
        Real.exp (t ^ 2 * ∑ i ∈ s, variance (X i) μ) := by
      exact mul_le_mul_of_nonneg_left
        (mgf_sum_centered_le_exp_variance_sum_mul_sq X h_indep
          (fun i => (hmeas i).aemeasurable) hb s ht₁) (Real.exp_pos _).le
    _ = Real.exp (-t * ε + t ^ 2 * ∑ i ∈ s, variance (X i) μ) := by
      rw [← Real.exp_add]

/-- Optimized one-sided Bernstein inequality for independent centered
unit-interval variables. -/
theorem measureReal_sum_centered_le_exp_bernstein
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (h_indep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ s, (X i ω - ∫ ω, X i ω ∂μ)} ≤
      Real.exp (-ε ^ 2 /
        (2 * (2 * ∑ i ∈ s, variance (X i) μ + ε))) := by
  by_cases hε0 : ε = 0
  · subst ε
    convert (measureReal_le_one (μ := μ)
      (s := {ω | (0 : ℝ) ≤ ∑ i ∈ s, (X i ω - ∫ ω, X i ω ∂μ)})) using 1
    all_goals simp
  have hεpos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
  let V : ℝ := ∑ i ∈ s, variance (X i) μ
  let D : ℝ := 2 * V + ε
  let t : ℝ := ε / D
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => variance_nonneg _ _
  have hD : 0 < D := by dsimp [D]; positivity
  have ht₀ : 0 ≤ t := (div_pos hεpos hD).le
  have ht_le : t ≤ 1 := by
    apply (div_le_one hD).2
    dsimp [D]
    linarith
  have ht₁ : |t| ≤ 1 := by rwa [abs_of_nonneg ht₀]
  have htail := measureReal_sum_centered_le_exp_of_tilt X h_indep hmeas hb s ht₀ ht₁ ε
  have hexponent : -t * ε + t ^ 2 * V ≤ -ε ^ 2 / (2 * D) := by
    have hid : -t * ε + t ^ 2 * V = -ε ^ 2 / (2 * D) - ε ^ 3 / (2 * D ^ 2) := by
      dsimp [t]
      field_simp [hD.ne']
      ring
    rw [hid]
    have hnonneg : 0 ≤ ε ^ 3 / (2 * D ^ 2) := by positivity
    linarith
  exact htail.trans (Real.exp_le_exp.mpr hexponent)

/-- One-sided Bernstein inequality in the usual uncentered-sum notation. -/
theorem measureReal_sum_sub_le_exp_bernstein
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (h_indep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ (∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ ω, X i ω ∂μ} ≤
      Real.exp (-ε ^ 2 /
        (2 * (2 * ∑ i ∈ s, variance (X i) μ + ε))) := by
  simpa only [Finset.sum_sub_distrib] using
    measureReal_sum_centered_le_exp_bernstein X h_indep hmeas hb s hε

/-- Two-sided Bernstein inequality for finite independent families taking
values in `[0,1]`.  The variance sum, not the cardinality, controls the small
deviation regime. -/
theorem measureReal_abs_sum_sub_le_exp_bernstein
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (h_indep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ ω, X i ω ∂μ|} ≤
      2 * Real.exp (-ε ^ 2 /
        (2 * (2 * ∑ i ∈ s, variance (X i) μ + ε))) := by
  let Z : ι → Ω → ℝ := fun i ω => 1 - X i ω
  have hIntX : ∀ i, Integrable (X i) μ := fun i =>
    Integrable.of_mem_Icc 0 1 (hmeas i).aemeasurable (hb i)
  have hIntZ : ∀ i, (∫ ω, Z i ω ∂μ) = 1 - ∫ ω, X i ω ∂μ := by
    intro i
    dsimp [Z]
    rw [integral_sub (integrable_const 1) (hIntX i)]
    simp
  have h_indepZ : iIndepFun Z μ := by
    simpa only [Z, Function.comp_def] using
      h_indep.comp (fun _i x => 1 - x) (fun _ => measurable_const.sub measurable_id)
  have hmeasZ : ∀ i, Measurable (Z i) := fun i => measurable_const.sub (hmeas i)
  have hbZ : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    filter_upwards [hb i] with ω hω
    exact ⟨by linarith [hω.2], by linarith [hω.1]⟩
  have hZvar : (∑ i ∈ s, variance (Z i) μ) = ∑ i ∈ s, variance (X i) μ := by
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Z] using variance_const_sub (hmeas i).aestronglyMeasurable (1 : ℝ)
  have hcenterZ (ω : Ω) :
      (∑ i ∈ s, Z i ω) - ∑ i ∈ s, ∫ ω, Z i ω ∂μ =
        -((∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ ω, X i ω ∂μ) := by
    simp_rw [hIntZ]
    simp only [Z, Finset.sum_sub_distrib]
    ring
  have hupper := measureReal_sum_sub_le_exp_bernstein X h_indep hmeas hb s hε
  have hlower : μ.real {ω | ε ≤
      -((∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ ω, X i ω ∂μ)} ≤
      Real.exp (-ε ^ 2 /
        (2 * (2 * ∑ i ∈ s, variance (X i) μ + ε))) := by
    simpa only [hcenterZ, hZvar] using
      measureReal_sum_sub_le_exp_bernstein Z h_indepZ hmeasZ hbZ s hε
  have hsubset : {ω | ε ≤ |(∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ ω, X i ω ∂μ|} ⊆
      {ω | ε ≤ (∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ ω, X i ω ∂μ} ∪
      {ω | ε ≤ -((∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ ω, X i ω ∂μ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_total 0 ((∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ ω, X i ω ∂μ) with h | h
    · exact Or.inl (le_trans hω (le_of_eq (abs_of_nonneg h)))
    · exact Or.inr (le_trans hω (le_of_eq (abs_of_nonpos h)))
  calc
    μ.real {ω | ε ≤ |(∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ ω, X i ω ∂μ|} ≤
        μ.real ({ω | ε ≤ (∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ ω, X i ω ∂μ} ∪
          {ω | ε ≤ -((∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ ω, X i ω ∂μ)}) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ μ.real {ω | ε ≤ (∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ ω, X i ω ∂μ} +
        μ.real {ω | ε ≤ -((∑ i ∈ s, X i ω) - ∑ i ∈ s, ∫ ω, X i ω ∂μ)} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 /
          (2 * (2 * ∑ i ∈ s, variance (X i) μ + ε))) +
        Real.exp (-ε ^ 2 /
          (2 * (2 * ∑ i ∈ s, variance (X i) μ + ε))) := add_le_add hupper hlower
    _ = 2 * Real.exp (-ε ^ 2 /
        (2 * (2 * ∑ i ∈ s, variance (X i) μ + ε))) := by ring

/-- Increasing a uniform variance majorant weakens the Bernstein exponent. -/
lemma bernstein_exponent_mono {ε V W : ℝ} (hε : 0 ≤ ε) (hV : 0 ≤ V)
    (hVW : V ≤ W) :
    -ε ^ 2 / (2 * (2 * V + ε)) ≤ -ε ^ 2 / (2 * (2 * W + ε)) := by
  by_cases hD : 2 * V + ε = 0
  · have hε0 : ε = 0 := by nlinarith
    subst ε
    simp
  have hDpos : 0 < 2 * V + ε := lt_of_le_of_ne
    (add_nonneg (mul_nonneg (by norm_num) hV) hε) (Ne.symm hD)
  rw [neg_div, neg_div, neg_le_neg_iff]
  apply div_le_div_of_nonneg_left (sq_nonneg ε) (mul_pos (by norm_num) hDpos)
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by norm_num)

/-- Finite union form of Bernstein's inequality.  All deviation events for a
family of coordinate subsets are controlled simultaneously, with only the
family cardinality and a uniform variance majorant in the final bound. -/
theorem measureReal_exists_abs_sum_sub_le_exp_bernstein
    {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (h_indep : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (A : Finset κ) (I : κ → Finset ι) {V ε : ℝ}
    (hvar : ∀ a ∈ A, (∑ i ∈ I a, variance (X i) μ) ≤ V) (hε : 0 ≤ ε) :
    μ.real {ω | ∃ a ∈ A, ε ≤
      |(∑ i ∈ I a, X i ω) - ∑ i ∈ I a, ∫ ω, X i ω ∂μ|} ≤
        (A.card : ℝ) * (2 * Real.exp (-ε ^ 2 / (2 * (2 * V + ε)))) := by
  classical
  let bad : κ → Set Ω := fun a => {ω | ε ≤
    |(∑ i ∈ I a, X i ω) - ∑ i ∈ I a, ∫ ω, X i ω ∂μ|}
  have hset : {ω | ∃ a ∈ A, ε ≤
      |(∑ i ∈ I a, X i ω) - ∑ i ∈ I a, ∫ ω, X i ω ∂μ|} =
      ⋃ a ∈ A, bad a := by
    ext ω
    simp only [bad, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  have hbad (a : κ) (ha : a ∈ A) : μ.real (bad a) ≤
      2 * Real.exp (-ε ^ 2 / (2 * (2 * V + ε))) := by
    have htail := measureReal_abs_sum_sub_le_exp_bernstein
      X h_indep hmeas hb (I a) hε
    have hVa : 0 ≤ ∑ i ∈ I a, variance (X i) μ :=
      Finset.sum_nonneg fun i _ => variance_nonneg _ _
    exact htail.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (bernstein_exponent_mono hε hVa (hvar a ha)))
      (by norm_num))
  rw [hset]
  calc
    μ.real (⋃ a ∈ A, bad a) ≤ ∑ a ∈ A, μ.real (bad a) :=
      measureReal_biUnion_finset_le A bad
    _ ≤ ∑ _a ∈ A, 2 * Real.exp (-ε ^ 2 / (2 * (2 * V + ε))) := by
      exact Finset.sum_le_sum hbad
    _ = (A.card : ℝ) * (2 * Real.exp (-ε ^ 2 / (2 * (2 * V + ε)))) := by
      simp [nsmul_eq_mul]

end LargestTypicalDegrees.Concentration
