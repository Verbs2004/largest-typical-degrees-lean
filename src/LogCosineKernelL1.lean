/-
Absolute-integrability bounds for the logarithmic cosine kernel.

For `1 ≤ c`, an explicit piecewise majorant has integral
`5/192 + 1 + log(c)/2`.  Scaling gives the cubic-moment bound used for
Fubini on the squared-Bessel independent pair.
-/
import LogCosineKernel

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory Set

namespace LargestTypicalDegrees

/-- The linear/near and inverse-cube/far parts of the absolute majorant. -/
noncomputable def logCosineL1Base (u : ℝ) : ℝ :=
  if u < 1 then (5 / 96 : ℝ) * u else 2 / u ^ 3

/-- An absolute majorant for the cutoff kernel, with `1 ≤ c`. -/
noncomputable def logCosineL1Majorant (c u : ℝ) : ℝ :=
  logCosineL1Base u + (Set.Ico 1 c).indicator (fun u : ℝ => 1 / (2 * u)) u

lemma integrableOn_two_div_cube {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => 2 / u ^ 3) (Set.Ioi c) := by
  have hmajor : IntegrableOn (fun u : ℝ => 2 * u ^ (-3 : ℝ)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hc).const_mul 2
  apply hmajor.congr_fun _ measurableSet_Ioi
  intro u hu
  have hu0 : 0 < u := hc.trans hu
  have hrpow : u ^ (-3 : ℝ) = 1 / u ^ 3 := by
    rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hu0.le,
      one_div]
    have hpow : u ^ (3 : ℝ) = u ^ (3 : ℕ) := Real.rpow_natCast u 3
    rw [hpow]
  dsimp only
  rw [hrpow]
  ring

lemma integral_two_div_cube {c : ℝ} (hc : 0 < c) :
    (∫ u in Set.Ioi c, 2 / u ^ 3) = 1 / c ^ 2 := by
  have heq : (∫ u in Set.Ioi c, 2 / u ^ 3) =
      ∫ u in Set.Ioi c, 2 * u ^ (-3 : ℝ) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hc.trans hu
    have hrpow : u ^ (-3 : ℝ) = 1 / u ^ 3 := by
      rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hu0.le,
        one_div]
      have hpow : u ^ (3 : ℝ) = u ^ (3 : ℕ) := Real.rpow_natCast u 3
      rw [hpow]
    change 2 / u ^ 3 = 2 * u ^ (-3 : ℝ)
    rw [hrpow]
    ring
  rw [heq, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hc]
  have hrpow : c ^ (-3 + 1 : ℝ) = 1 / c ^ 2 := by
    rw [show (-3 + 1 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hc.le,
      one_div]
    have hpow : c ^ (2 : ℝ) = c ^ (2 : ℕ) := Real.rpow_natCast c 2
    rw [hpow]
  rw [hrpow]
  field_simp [hc.ne']
  ring

lemma integral_logCosineL1Base_near :
    (∫ u in Set.Ioo 0 1, logCosineL1Base u) = 5 / 192 := by
  have hfun : Set.EqOn logCosineL1Base (fun u : ℝ => (5 / 96 : ℝ) * u)
      (Set.Ioo 0 1) := by
    intro u hu
    simp [logCosineL1Base, hu.2]
  rw [setIntegral_congr_fun measurableSet_Ioo hfun, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_id]
  norm_num

lemma integral_logCosineL1Base_far :
    (∫ u in Set.Ici 1, logCosineL1Base u) = 1 := by
  have hfun : Set.EqOn logCosineL1Base (fun u : ℝ => 2 / u ^ 3) (Set.Ici 1) := by
    intro u hu
    simp [logCosineL1Base, not_lt_of_ge (show 1 ≤ u from hu)]
  rw [setIntegral_congr_fun measurableSet_Ici hfun, integral_Ici_eq_integral_Ioi,
    integral_two_div_cube zero_lt_one]
  norm_num

lemma integrableOn_logCosineL1Base :
    IntegrableOn logCosineL1Base (Set.Ioi 0) := by
  have hnear : IntegrableOn logCosineL1Base (Set.Ioo 0 1) := by
    have hcont : IntegrableOn (fun u : ℝ => (5 / 96 : ℝ) * u) (Set.Ioo 0 1) := by
      have hcc : IntegrableOn (fun u : ℝ => (5 / 96 : ℝ) * u) (Set.Icc 0 1) :=
        (by fun_prop : Continuous (fun u : ℝ => (5 / 96 : ℝ) * u)).continuousOn.integrableOn_compact
          (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (1 : ℝ)))
      exact hcc.mono_set Set.Ioo_subset_Icc_self
    apply hcont.congr_fun _ measurableSet_Ioo
    intro u hu
    simp [logCosineL1Base, hu.2]
  have hfar : IntegrableOn logCosineL1Base (Set.Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply (integrableOn_two_div_cube zero_lt_one).congr_fun _ measurableSet_Ioi
    intro u hu
    simp [logCosineL1Base, not_lt_of_ge (show 1 ≤ u from hu.le)]
  have h := hnear.union hfar
  rwa [Set.Ioo_union_Ici_eq_Ioi zero_lt_one] at h

lemma integral_logCosineL1Base :
    (∫ u in Set.Ioi 0, logCosineL1Base u) = 5 / 192 + 1 := by
  have hd : Disjoint (Set.Ioo (0 : ℝ) (1 : ℝ)) (Set.Ici 1) := by
    rw [Set.disjoint_left]
    intro u hu hmem
    exact (not_lt_of_ge hmem) hu.2
  have hunion : Set.Ioo (0 : ℝ) 1 ∪ Set.Ici 1 = Set.Ioi 0 :=
    Set.Ioo_union_Ici_eq_Ioi zero_lt_one
  have hleft : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 := hunion ▸ Set.subset_union_left
  have hright : Set.Ici (1 : ℝ) ⊆ Set.Ioi 0 := hunion ▸ Set.subset_union_right
  rw [← hunion,
    setIntegral_union (f := logCosineL1Base) (μ := volume) hd measurableSet_Ici
      (integrableOn_logCosineL1Base.mono_set hleft)
      (integrableOn_logCosineL1Base.mono_set hright),
    integral_logCosineL1Base_near, integral_logCosineL1Base_far]

lemma integral_logCosineL1Correction {c : ℝ} (hc : 1 ≤ c) :
    (∫ u in Set.Ioi 0, (Set.Ico 1 c).indicator (fun u : ℝ => 1 / (2 * u)) u) =
      Real.log c / 2 := by
  rw [setIntegral_indicator measurableSet_Ico]
  have hsub : Set.Ico 1 c ⊆ Set.Ioi 0 := by
    intro u hu
    exact zero_lt_one.trans_le hu.1
  rw [Set.inter_eq_right.mpr hsub, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hc]
  have hform : (fun u : ℝ => 1 / (2 * u)) = fun u => (1 / 2 : ℝ) * u⁻¹ := by
    funext u
    ring
  rw [hform, intervalIntegral.integral_const_mul,
    integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hc), div_one]
  ring

lemma integrable_logCosineL1Correction (c : ℝ) :
    Integrable ((Set.Ico 1 c).indicator (fun u : ℝ => 1 / (2 * u))) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ico
  have hcc : IntegrableOn (fun u : ℝ => 1 / (2 * u)) (Set.Icc 1 c) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro u hu
    have hu0 : 0 < u := zero_lt_one.trans_le hu.1
    positivity
  exact hcc.mono_set Set.Ico_subset_Icc_self

lemma integrableOn_logCosineL1Majorant {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (logCosineL1Majorant c) (Set.Ioi 0) := by
  unfold logCosineL1Majorant
  exact integrableOn_logCosineL1Base.add (integrable_logCosineL1Correction c).integrableOn

lemma integral_logCosineL1Majorant {c : ℝ} (hc : 1 ≤ c) :
    (∫ u in Set.Ioi 0, logCosineL1Majorant c u) =
      5 / 192 + 1 + Real.log c / 2 := by
  unfold logCosineL1Majorant
  rw [integral_add integrableOn_logCosineL1Base
    (integrable_logCosineL1Correction c).integrableOn,
    integral_logCosineL1Base, integral_logCosineL1Correction hc]

lemma measurable_cutoffLogCosineKernel (c : ℝ) :
    Measurable (cutoffLogCosineKernel c) := by
  unfold cutoffLogCosineKernel
  apply Measurable.div
  · apply Measurable.add (Real.measurable_cos.sub measurable_const)
    apply Measurable.mul (by fun_prop)
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const
  · fun_prop

lemma norm_cutoffLogCosineKernel_le {c u : ℝ} (hc : 1 ≤ c) (hu : 0 < u) :
    ‖cutoffLogCosineKernel c u‖ ≤ logCosineL1Majorant c u := by
  by_cases hu1 : u < 1
  · have huc : u < c := hu1.trans_le hc
    have hmajor : logCosineL1Majorant c u = (5 / 96 : ℝ) * u := by
      simp [logCosineL1Majorant, logCosineL1Base, hu1, huc,
        Set.indicator_of_notMem, abs_of_pos hu]
    rw [hmajor]
    have habs : |u| ≤ 1 := by rw [abs_of_pos hu]; exact hu1.le
    have hbound := norm_nearLogCosineKernel_le habs
    rw [abs_of_pos hu] at hbound
    have heq : cutoffLogCosineKernel c u = nearLogCosineKernel u := by
      simp [cutoffLogCosineKernel, nearLogCosineKernel, huc]
    rw [heq]
    exact hbound
  · have hu1' : 1 ≤ u := le_of_not_gt hu1
    have hbase : logCosineL1Base u = 2 / u ^ 3 := by
      simp [logCosineL1Base, hu1]
    have hcos : |Real.cos u - 1| ≤ 2 := by
      have h1 := Real.neg_one_le_cos u
      have h2 := Real.cos_le_one u
      rw [abs_le]
      constructor <;> linarith
    have htail : ‖(Real.cos u - 1) / u ^ 3‖ ≤ 2 / u ^ 3 := by
      simp only [norm_div, norm_pow, Real.norm_eq_abs, abs_of_pos hu]
      exact div_le_div_of_nonneg_right hcos (by positivity)
    have hcorr : ‖(u ^ 2 / 2 * (if u < c then 1 else 0)) / u ^ 3‖ ≤
        (Set.Ico 1 c).indicator (fun u : ℝ => 1 / (2 * u)) u := by
      by_cases huc : u < c
      · have hmem : u ∈ Set.Ico 1 c := ⟨hu1', huc⟩
        rw [Set.indicator_of_mem hmem]
        simp only [huc, if_true, norm_div, norm_mul, norm_pow, Real.norm_eq_abs,
          abs_of_pos hu, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1)]
        have hu0 : u ≠ 0 := hu.ne'
        field_simp [hu0]
        ring_nf
        exact le_rfl
      · have hmem : u ∉ Set.Ico 1 c := by simp [huc]
        simp [hmem, huc]
    unfold logCosineL1Majorant
    rw [hbase]
    calc
      ‖cutoffLogCosineKernel c u‖ = ‖(Real.cos u - 1) / u ^ 3 +
          (u ^ 2 / 2 * (if u < c then 1 else 0)) / u ^ 3‖ := by
        unfold cutoffLogCosineKernel
        rw [add_div]
      _ ≤ ‖(Real.cos u - 1) / u ^ 3‖ +
          ‖(u ^ 2 / 2 * (if u < c then 1 else 0)) / u ^ 3‖ := norm_add_le _ _
      _ ≤ _ := add_le_add htail hcorr

lemma integrableOn_norm_cutoffLogCosineKernel {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun u => ‖cutoffLogCosineKernel c u‖) (Set.Ioi 0) := by
  apply Integrable.mono' (integrableOn_logCosineL1Majorant hc)
    (measurable_cutoffLogCosineKernel c).norm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_cutoffLogCosineKernel_le hc hu

lemma integral_norm_cutoffLogCosineKernel_le {c : ℝ} (hc : 1 ≤ c) :
    (∫ u in Set.Ioi 0, ‖cutoffLogCosineKernel c u‖) ≤
      5 / 192 + 1 + Real.log c / 2 := by
  rw [← integral_logCosineL1Majorant hc]
  apply integral_mono_ae (integrableOn_norm_cutoffLogCosineKernel hc)
    (integrableOn_logCosineL1Majorant hc)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact norm_cutoffLogCosineKernel_le hc hu

lemma integral_norm_logCosineKernel_eq_of_pos {y : ℝ} (hy : 0 < y) :
    (∫ u in Set.Ioi 0, ‖logCosineKernel y u‖) =
      y ^ 2 * ∫ u in Set.Ioi 0, ‖cutoffLogCosineKernel y u‖ := by
  have hfun : (fun u => ‖logCosineKernel y u‖) = fun u =>
      y ^ 3 * ‖cutoffLogCosineKernel y (y * u)‖ := by
    funext u
    have h := integral_logCosineKernel_of_pos hy
    have hpoint : logCosineKernel y u = y ^ 3 * cutoffLogCosineKernel y (y * u) := by
      unfold logCosineKernel cutoffLogCosineKernel
      have hcut : y * u < y ↔ u < 1 := by
        constructor
        · intro hlt
          by_contra hn
          have hu1 : 1 ≤ u := le_of_not_gt hn
          have hle := mul_le_mul_of_nonneg_left hu1 hy.le
          nlinarith
        · intro hlt
          have hm := mul_lt_mul_of_pos_left hlt hy
          nlinarith
      rw [if_congr hcut rfl rfl]
      field_simp [hy.ne'] <;> ring
    rw [hpoint, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < y ^ 3)]
  rw [hfun, integral_const_mul,
    integral_comp_mul_left_Ioi (fun u => ‖cutoffLogCosineKernel y u‖) 0 hy,
    mul_zero, smul_eq_mul]
  field_simp [hy.ne'] <;> ring

lemma integral_norm_logCosineKernel_le {y : ℝ} (hy : 1 ≤ y) :
    (∫ u in Set.Ioi 0, ‖logCosineKernel y u‖) ≤ 2 * (y ^ 2 + y ^ 3) := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  rw [integral_norm_logCosineKernel_eq_of_pos hy0]
  have hmain := integral_norm_cutoffLogCosineKernel_le hy
  have hlog : Real.log y ≤ y := by
    have h := Real.log_le_sub_one_of_pos hy0
    linarith
  have hconst : 5 / 192 + 1 + Real.log y / 2 ≤ 2 + y := by
    norm_num at *
    linarith
  calc
    y ^ 2 * (∫ u in Set.Ioi 0, ‖cutoffLogCosineKernel y u‖) ≤
        y ^ 2 * (5 / 192 + 1 + Real.log y / 2) :=
      mul_le_mul_of_nonneg_left hmain (sq_nonneg y)
    _ ≤ y ^ 2 * (2 + y) := mul_le_mul_of_nonneg_left hconst (sq_nonneg y)
    _ ≤ 2 * (y ^ 2 + y ^ 3) := by nlinarith [sq_nonneg y]

end LargestTypicalDegrees
