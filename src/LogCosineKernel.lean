/-
The logarithmic second-moment cosine kernel.

The removable quartic singularity is made continuous at zero using
`Real.cos_bound`.  A cutoff-indexed kernel gives the exact logarithmic
scaling identity without differentiating an improper integral.
-/
import ArcsinePairMoments

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory Set

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The numerator with the quadratic Taylor term always present. -/
noncomputable def nearLogCosineKernel (u : ℝ) : ℝ :=
  (Real.cos u - 1 + u ^ 2 / 2) / u ^ 3

lemma nearLogCosineKernel_zero : nearLogCosineKernel 0 = 0 := by
  simp [nearLogCosineKernel]

lemma norm_nearLogCosineKernel_le {u : ℝ} (hu : |u| ≤ 1) :
    ‖nearLogCosineKernel u‖ ≤ (5 / 96 : ℝ) * |u| := by
  by_cases hu0 : u = 0
  · subst u
    simp [nearLogCosineKernel]
  have hcos := Real.cos_bound hu
  have hnum : |Real.cos u - 1 + u ^ 2 / 2| ≤ |u| ^ 4 * (5 / 96 : ℝ) := by
    have heq : Real.cos u - 1 + u ^ 2 / 2 = Real.cos u - (1 - u ^ 2 / 2) := by
      ring
    rw [heq]
    exact hcos
  simp only [nearLogCosineKernel, norm_div, norm_pow, Real.norm_eq_abs]
  calc
    |Real.cos u - 1 + u ^ 2 / 2| / |u| ^ 3 ≤
        (|u| ^ 4 * (5 / 96 : ℝ)) / |u| ^ 3 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = (5 / 96 : ℝ) * |u| := by
      have habs : |u| ≠ 0 := abs_ne_zero.mpr hu0
      field_simp [habs]

lemma continuous_nearLogCosineKernel : Continuous nearLogCosineKernel := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst u
    have hlim : Tendsto nearLogCosineKernel (𝓝 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      apply squeeze_zero' (Eventually.of_forall fun u => norm_nonneg _)
      · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 by norm_num)] with u hu
        have hu' : |u| < 1 := by simpa [Real.dist_eq] using hu
        exact norm_nearLogCosineKernel_le hu'.le
      · have hg : Tendsto (fun u : ℝ => (5 / 96 : ℝ) * |u|) (𝓝 0)
            (𝓝 ((5 / 96 : ℝ) * |0|)) :=
          (continuous_const.mul continuous_abs).tendsto (0 : ℝ)
        simpa using hg
    exact continuousAt_of_tendsto_nhds (by simpa using hlim)
  · exact (by
      unfold nearLogCosineKernel
      fun_prop (disch := aesop) :
      ContinuousAt nearLogCosineKernel u)

/-- The same kernel with its quadratic correction cut off at `c`. -/
noncomputable def cutoffLogCosineKernel (c u : ℝ) : ℝ :=
  (Real.cos u - 1 + u ^ 2 / 2 * (if u < c then 1 else 0)) / u ^ 3

lemma integrableOn_cos_sub_one_div_cube {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => (Real.cos u - 1) / u ^ 3) (Set.Ioi c) := by
  have hmajor : IntegrableOn (fun u : ℝ => 2 * u ^ (-3 : ℝ)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hc).const_mul 2
  apply Integrable.mono' hmajor
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro u hu
      exact pow_ne_zero 3 (ne_of_gt (hc.trans hu))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have huc : c < u := hu
    have hu0 : 0 < u := hc.trans huc
    have hcos : |Real.cos u - 1| ≤ 2 := by
      have h1 := Real.neg_one_le_cos u
      have h2 := Real.cos_le_one u
      rw [abs_le]
      constructor <;> linarith
    simp only [norm_div, norm_pow, Real.norm_eq_abs, abs_of_pos hu0]
    have hrpow : u ^ (-3 : ℝ) = 1 / u ^ 3 := by
      rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hu0.le,
        one_div]
      have hpow : u ^ (3 : ℝ) = u ^ (3 : ℕ) := Real.rpow_natCast u 3
      rw [hpow]
    rw [hrpow]
    calc
      |Real.cos u - 1| / u ^ 3 ≤ 2 / u ^ 3 :=
        div_le_div_of_nonneg_right hcos (by positivity)
      _ = 2 * (1 / u ^ 3) := by ring

lemma integrableOn_cutoffLogCosineKernel {c : ℝ} (hc : 0 < c) :
    IntegrableOn (cutoffLogCosineKernel c) (Set.Ioi 0) := by
  have hnear : IntegrableOn (cutoffLogCosineKernel c) (Set.Ioo 0 c) := by
    have hcont : IntegrableOn nearLogCosineKernel (Set.Ioo 0 c) := by
      apply (continuous_nearLogCosineKernel.continuousOn.integrableOn_compact
        (isCompact_Icc : IsCompact (Set.Icc 0 c))).mono_set
      exact Set.Ioo_subset_Icc_self
    apply hcont.congr_fun _ measurableSet_Ioo
    intro u hu
    simp only [cutoffLogCosineKernel, nearLogCosineKernel]
    rw [if_pos hu.2]
    ring
  have htail : IntegrableOn (cutoffLogCosineKernel c) (Set.Ici c) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply (integrableOn_cos_sub_one_div_cube hc).congr_fun _ measurableSet_Ioi
    intro u hu
    simp only [cutoffLogCosineKernel]
    rw [if_neg (not_lt_of_ge hu.le)]
    ring
  have hu := hnear.union htail
  rwa [Set.Ioo_union_Ici_eq_Ioi hc] at hu

/-- The difference of two cutoffs is a signed reciprocal on an interval. -/
noncomputable def cutoffLogDifference (c u : ℝ) : ℝ :=
  (1 / (2 * u)) * ((if u < c then 1 else 0) - (if u < 1 then 1 else 0))

lemma cutoffLogCosineKernel_sub_one {c : ℝ} (hc : 0 < c) (u : ℝ) :
    cutoffLogCosineKernel c u - cutoffLogCosineKernel 1 u =
      cutoffLogDifference c u := by
  by_cases hu : u = 0
  · subst u
    simp [cutoffLogCosineKernel, cutoffLogDifference, hc]
  · unfold cutoffLogCosineKernel cutoffLogDifference
    by_cases huc : u < c <;> by_cases hu1 : u < 1 <;>
      simp [huc, hu1] <;> field_simp [hu] <;> ring

lemma integral_cutoffLogDifference {c : ℝ} (hc : 0 < c) :
    (∫ u in Set.Ioi 0, cutoffLogDifference c u) = Real.log c / 2 := by
  by_cases hc1 : c < 1
  · have hfun : cutoffLogDifference c = fun u =>
        -(Set.Ico c 1).indicator (fun u : ℝ => 1 / (2 * u)) u := by
      funext u
      by_cases hmem : u ∈ Set.Ico c 1
      · have hcu : c ≤ u := hmem.1
        have hu1 : u < 1 := hmem.2
        have huc : ¬u < c := not_lt_of_ge hcu
        simp [cutoffLogDifference, hmem, hcu, hu1, huc]
      · by_cases hcu : c ≤ u
        · have hu1 : ¬u < 1 := fun h => hmem ⟨hcu, h⟩
          have huc : ¬u < c := not_lt_of_ge hcu
          simp [cutoffLogDifference, hmem, hcu, hu1, huc]
        · have huc : u < c := lt_of_not_ge hcu
          by_cases hu1 : u < 1
          · simp [cutoffLogDifference, hmem, hcu, hu1, huc]
          · exact (hu1 (huc.trans hc1)).elim
    rw [hfun, integral_neg, setIntegral_indicator measurableSet_Ico]
    have hsub : Set.Ico c 1 ⊆ Set.Ioi 0 := by
      intro u hu
      exact hc.trans_le hu.1
    rw [Set.inter_eq_right.mpr hsub, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hc1.le]
    have hform : (fun u : ℝ => 1 / (2 * u)) = fun u => (1 / 2 : ℝ) * u⁻¹ := by
      funext u
      ring
    rw [hform, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hc zero_lt_one, Real.log_div one_ne_zero hc.ne',
      Real.log_one]
    ring
  · have hc1' : 1 ≤ c := le_of_not_gt hc1
    have hfun : cutoffLogDifference c =
        (Set.Ico 1 c).indicator (fun u : ℝ => 1 / (2 * u)) := by
      funext u
      by_cases hmem : u ∈ Set.Ico 1 c
      · have h1u : 1 ≤ u := hmem.1
        have huc : u < c := hmem.2
        have hu1 : ¬u < 1 := not_lt_of_ge h1u
        simp [cutoffLogDifference, hmem, h1u, huc, hu1]
      · by_cases h1u : 1 ≤ u
        · have huc : ¬u < c := fun h => hmem ⟨h1u, h⟩
          have hu1 : ¬u < 1 := not_lt_of_ge h1u
          simp [cutoffLogDifference, hmem, h1u, huc, hu1]
        · have hu1 : u < 1 := lt_of_not_ge h1u
          by_cases huc : u < c
          · simp [cutoffLogDifference, hmem, h1u, huc, hu1]
          · exact (huc (hu1.trans_le hc1')).elim
    rw [hfun, setIntegral_indicator measurableSet_Ico]
    have hsub : Set.Ico 1 c ⊆ Set.Ioi 0 := by
      intro u hu
      exact zero_lt_one.trans_le hu.1
    rw [Set.inter_eq_right.mpr hsub, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hc1']
    have hform : (fun u : ℝ => 1 / (2 * u)) = fun u => (1 / 2 : ℝ) * u⁻¹ := by
      funext u
      ring
    rw [hform, intervalIntegral.integral_const_mul,
      integral_inv_of_pos zero_lt_one hc, div_one]
    ring

lemma integral_cutoffLogCosineKernel {c : ℝ} (hc : 0 < c) :
    (∫ u in Set.Ioi 0, cutoffLogCosineKernel c u) =
      (∫ u in Set.Ioi 0, cutoffLogCosineKernel 1 u) + Real.log c / 2 := by
  have h1 := integrableOn_cutoffLogCosineKernel zero_lt_one
  have hcint := integrableOn_cutoffLogCosineKernel hc
  calc
    (∫ u in Set.Ioi 0, cutoffLogCosineKernel c u) =
        ∫ u in Set.Ioi 0, cutoffLogCosineKernel 1 u +
          (cutoffLogCosineKernel c u - cutoffLogCosineKernel 1 u) := by
      apply integral_congr_ae
      filter_upwards [] with u
      ring
    _ = (∫ u in Set.Ioi 0, cutoffLogCosineKernel 1 u) +
        ∫ u in Set.Ioi 0, (cutoffLogCosineKernel c u -
          cutoffLogCosineKernel 1 u) := integral_add h1 (hcint.sub h1)
    _ = (∫ u in Set.Ioi 0, cutoffLogCosineKernel 1 u) +
        ∫ u in Set.Ioi 0, cutoffLogDifference c u := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with u
      exact cutoffLogCosineKernel_sub_one hc u
    _ = _ := by rw [integral_cutoffLogDifference hc]

/-- The Fourier kernel from TeX Lemma `mean`, Step 3. -/
noncomputable def logCosineKernel (y u : ℝ) : ℝ :=
  (Real.cos (u * y) - 1 + (u * y) ^ 2 / 2 * (if u < 1 then 1 else 0)) / u ^ 3

/-- Its additive constant, evaluated at `y = 1`. -/
noncomputable def logCosineConstant : ℝ :=
  ∫ u in Set.Ioi 0, cutoffLogCosineKernel 1 u

lemma logCosineKernel_abs (y u : ℝ) : logCosineKernel |y| u = logCosineKernel y u := by
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hy]
  · rw [abs_of_neg (lt_of_not_ge hy)]
    unfold logCosineKernel
    rw [show u * -y = -(u * y) by ring, Real.cos_neg]
    ring_nf

lemma integral_logCosineKernel_of_pos {y : ℝ} (hy : 0 < y) :
    (∫ u in Set.Ioi 0, logCosineKernel y u) =
      y ^ 2 * ((∫ u in Set.Ioi 0, cutoffLogCosineKernel 1 u) + Real.log y / 2) := by
  have hfun : logCosineKernel y = fun u =>
      y ^ 3 * cutoffLogCosineKernel y (y * u) := by
    funext u
    unfold logCosineKernel cutoffLogCosineKernel
    have hcut : y * u < y ↔ u < 1 := by
      constructor
      · intro h
        by_contra hn
        have hu1 : 1 ≤ u := le_of_not_gt hn
        have hle := mul_le_mul_of_nonneg_left hu1 hy.le
        nlinarith
      · intro h
        have hlt := mul_lt_mul_of_pos_left h hy
        nlinarith
    rw [if_congr hcut rfl rfl]
    field_simp [hy.ne'] <;> ring
  rw [hfun, integral_const_mul,
    integral_comp_mul_left_Ioi (cutoffLogCosineKernel y) 0 hy, mul_zero,
    smul_eq_mul, integral_cutoffLogCosineKernel hy]
  have hy0 : y ≠ 0 := hy.ne'
  field_simp [hy0] <;> ring

/-- **Logarithmic second-moment Fourier identity.** -/
theorem integral_logCosineKernel (y : ℝ) :
    (∫ u in Set.Ioi 0, logCosineKernel y u) =
      (1 / 2 : ℝ) * logSecond y + logCosineConstant * y ^ 2 := by
  by_cases hy : y = 0
  · subst y
    simp [logCosineKernel, logSecond]
  · have hpos : 0 < |y| := abs_pos.mpr hy
    have h := integral_logCosineKernel_of_pos hpos
    have habs : (∫ u in Set.Ioi 0, logCosineKernel |y| u) =
        ∫ u in Set.Ioi 0, logCosineKernel y u := by
      apply integral_congr_ae
      filter_upwards [] with u
      exact logCosineKernel_abs y u
    rw [habs, integral_cutoffLogCosineKernel zero_lt_one] at h
    unfold logCosineConstant logSecond
    rw [h, Real.log_one, sq_abs]
    ring_nf

lemma integrableOn_logCosineKernel (y : ℝ) :
    IntegrableOn (logCosineKernel y) (Set.Ioi 0) := by
  by_cases hy : y = 0
  · subst y
    have hzero : logCosineKernel 0 = fun _ => (0 : ℝ) := by
      funext u
      simp [logCosineKernel]
    rw [hzero]
    exact integrableOn_zero
  · have hpos : 0 < |y| := abs_pos.mpr hy
    have hfun : logCosineKernel |y| = fun u =>
        |y| ^ 3 * cutoffLogCosineKernel |y| (|y| * u) := by
      funext u
      unfold logCosineKernel cutoffLogCosineKernel
      have hcut : |y| * u < |y| ↔ u < 1 := by
        constructor
        · intro h
          by_contra hn
          have hu1 : 1 ≤ u := le_of_not_gt hn
          have hle := mul_le_mul_of_nonneg_left hu1 hpos.le
          nlinarith
        · intro h
          have hlt := mul_lt_mul_of_pos_left h hpos
          nlinarith
      rw [if_congr hcut rfl rfl]
      field_simp [hpos.ne'] <;> ring
    have hInt : IntegrableOn (fun u =>
        |y| ^ 3 * cutoffLogCosineKernel |y| (|y| * u)) (Set.Ioi 0) := by
      apply Integrable.const_mul
      apply (integrableOn_Ioi_comp_mul_left_iff (cutoffLogCosineKernel |y|) 0 hpos).2
      simpa using integrableOn_cutoffLogCosineKernel hpos
    rw [← hfun] at hInt
    apply hInt.congr_fun _ measurableSet_Ioi
    intro u hu
    exact logCosineKernel_abs y u

end LargestTypicalDegrees
