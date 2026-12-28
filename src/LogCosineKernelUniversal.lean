/-
A uniform absolute-integrability bound for the logarithmic cosine kernel.

The small-cutoff case follows from the exact reciprocal difference.  Together
with the large-argument estimate this gives a single cubic-moment majorant.
-/
import LogCosineKernelL1

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory Set

namespace LargestTypicalDegrees

lemma integral_norm_cutoffLogDifference_of_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    (∫ u in Set.Ioi 0, ‖cutoffLogDifference c u‖) = -Real.log c / 2 := by
  by_cases heq : c = 1
  · subst c
    simp [cutoffLogDifference]
  have hlt : c < 1 := lt_of_le_of_ne hc1 heq
  have hfun : cutoffLogDifference c = fun u =>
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
        · exact (hu1 (huc.trans hlt)).elim
  have hnorm : (fun u => ‖cutoffLogDifference c u‖) = fun u =>
      (Set.Ico c 1).indicator (fun u : ℝ => 1 / (2 * u)) u := by
    rw [hfun]
    funext u
    by_cases hmem : u ∈ Set.Ico c 1
    · have hu0 : 0 < u := hc.trans_le hmem.1
      simp only [Set.indicator_of_mem hmem, norm_neg, Real.norm_eq_abs]
      exact abs_of_pos (by positivity : 0 < 1 / (2 * u))
    · simp [hmem]
  rw [hnorm, setIntegral_indicator measurableSet_Ico]
  have hsub : Set.Ico c 1 ⊆ Set.Ioi 0 := by
    intro u hu
    exact hc.trans_le hu.1
  rw [Set.inter_eq_right.mpr hsub, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hlt.le]
  have hform : (fun u : ℝ => 1 / (2 * u)) = fun u => (1 / 2 : ℝ) * u⁻¹ := by
    funext u
    ring
  rw [hform, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hc zero_lt_one, Real.log_div one_ne_zero hc.ne',
    Real.log_one]
  ring

lemma integral_norm_cutoffLogCosineKernel_le_of_le {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) :
    (∫ u in Set.Ioi 0, ‖cutoffLogCosineKernel c u‖) ≤
      5 / 192 + 1 - Real.log c / 2 := by
  have hC := integrableOn_cutoffLogCosineKernel hc
  have h1 := integrableOn_cutoffLogCosineKernel zero_lt_one
  have hdiff : IntegrableOn (fun u => ‖cutoffLogDifference c u‖) (Set.Ioi 0) := by
    apply MeasureTheory.IntegrableOn.congr_fun ((hC.sub h1).norm) _ measurableSet_Ioi
    intro u hu
    change ‖cutoffLogCosineKernel c u - cutoffLogCosineKernel 1 u‖ =
      ‖cutoffLogDifference c u‖
    rw [cutoffLogCosineKernel_sub_one hc u]
  calc
    (∫ u in Set.Ioi 0, ‖cutoffLogCosineKernel c u‖) ≤
        ∫ u in Set.Ioi 0, ‖cutoffLogCosineKernel 1 u‖ +
          ‖cutoffLogDifference c u‖ := by
      apply integral_mono_ae hC.norm (h1.norm.add hdiff)
      filter_upwards [] with u
      have h := cutoffLogCosineKernel_sub_one hc u
      calc
        ‖cutoffLogCosineKernel c u‖ = ‖cutoffLogCosineKernel 1 u +
            cutoffLogDifference c u‖ := by rw [← h]; ring_nf
        _ ≤ _ := norm_add_le _ _
    _ = (∫ u in Set.Ioi 0, ‖cutoffLogCosineKernel 1 u‖) +
        ∫ u in Set.Ioi 0, ‖cutoffLogDifference c u‖ :=
      integral_add h1.norm hdiff
    _ ≤ (5 / 192 + 1) + (-Real.log c / 2) := by
      have hbound : (∫ u in Set.Ioi 0, ‖cutoffLogCosineKernel 1 u‖) ≤
          5 / 192 + 1 := by
        simpa using integral_norm_cutoffLogCosineKernel_le (c := 1) le_rfl
      exact add_le_add hbound (le_of_eq (integral_norm_cutoffLogDifference_of_le hc hc1))
    _ = 5 / 192 + 1 - Real.log c / 2 := by ring

lemma integral_norm_logCosineKernel_le_universal (y : ℝ) :
    (∫ u in Set.Ioi 0, ‖logCosineKernel y u‖) ≤
      3 + 2 * (y ^ 2 + |y| ^ 3) := by
  by_cases hy : y = 0
  · subst y
    simp [logCosineKernel]
  have ha : 0 < |y| := abs_pos.mpr hy
  by_cases hlarge : 1 ≤ |y|
  · have habs : (∫ u in Set.Ioi 0, ‖logCosineKernel y u‖) =
        ∫ u in Set.Ioi 0, ‖logCosineKernel |y| u‖ := by
      apply integral_congr_ae
      filter_upwards [] with u
      rw [logCosineKernel_abs]
    rw [habs]
    exact (integral_norm_logCosineKernel_le hlarge).trans (by
      linarith [sq_abs y, sq_nonneg y, pow_nonneg (abs_nonneg y) 3])
  · have hsmall : |y| < 1 := lt_of_not_ge hlarge
    have habs : (∫ u in Set.Ioi 0, ‖logCosineKernel y u‖) =
        ∫ u in Set.Ioi 0, ‖logCosineKernel |y| u‖ := by
      apply integral_congr_ae
      filter_upwards [] with u
      rw [logCosineKernel_abs]
    rw [habs, integral_norm_logCosineKernel_eq_of_pos ha]
    have hmain := integral_norm_cutoffLogCosineKernel_le_of_le ha hsmall.le
    have hlog : Real.log (1 / |y|) ≤ 1 / |y| - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlogdef : Real.log (1 / |y|) = -Real.log |y| := by
      rw [Real.log_div one_ne_zero ha.ne', Real.log_one]
      ring
    rw [hlogdef] at hlog
    have hmul : |y| ^ 2 * (-Real.log |y|) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hlog (sq_nonneg |y|)
      have heq : |y| ^ 2 * (1 / |y| - 1) = |y| - |y| ^ 2 := by
        field_simp [ha.ne'] <;> ring
      rw [heq] at hm
      nlinarith [sq_nonneg (|y| - 1)]
    have hle : |y| ^ 2 * (∫ u in Set.Ioi 0, ‖cutoffLogCosineKernel |y| u‖) ≤
        |y| ^ 2 * (5 / 192 + 1 - Real.log |y| / 2) :=
      mul_le_mul_of_nonneg_left hmain (sq_nonneg _)
    apply hle.trans
    have ha2 : |y| ^ 2 ≤ 1 := by nlinarith [sq_nonneg |y|]
    have hnonneg : 0 ≤ |y| ^ 3 := by positivity
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    calc
      |y| ^ 2 * (5 / 192 + 1 - Real.log |y| / 2) =
          |y| ^ 2 * (5 / 192 + 1) + |y| ^ 2 * (-Real.log |y|) / 2 := by ring
      _ ≤ 2 + 1 / 2 := by nlinarith
      _ ≤ 3 + 2 * (y ^ 2 + |y| ^ 3) := by
        nlinarith [sq_nonneg y, pow_nonneg (abs_nonneg y) 3]

end LargestTypicalDegrees
