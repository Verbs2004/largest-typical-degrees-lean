/-
Exact majorants for the squared Bessel characteristic-function difference.

For `1 ≤ t`, the absolute-moment error majorant has integral at most `386`,
and the logarithmic-moment error majorant has integral `257 + 256*log t`.
-/
import ReferenceDifferenceFourier

open scoped BigOperators Topology Nat Real Complex ENNReal
open Filter MeasureTheory ProbabilityTheory Set Asymptotics

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The squared characteristic functions of `D` and `D₀` differ by this term. -/
noncomputable def characteristicSquareDifference (t u : ℝ) : ℝ :=
  besselJ 0 (PoissonMean.poissonArgument t u) ^ 2 - besselJ 0 (2 * t * u) ^ 2

/-- Absolute-moment frequency error. -/
noncomputable def characteristicAbsError (t u : ℝ) : ℝ :=
  ‖characteristicSquareDifference t u‖ / u ^ 2

/-- Logarithmic-moment frequency error. -/
noncomputable def characteristicLogError (t u : ℝ) : ℝ :=
  ‖characteristicSquareDifference t u‖ / u ^ 3

/-- Three explicit pieces for the absolute-moment majorant. -/
noncomputable def characteristicAbsMajorant (t u : ℝ) : ℝ :=
  (Set.Ico 0 (1 / t)).indicator (fun u : ℝ => 256 * t * u) u +
    (Set.Ico (1 / t) 1).indicator (fun _u : ℝ => (256 : ℝ)) u +
    (Set.Ici 1).indicator (fun u : ℝ => 2 / u ^ 2) u

/-- Three explicit pieces for the logarithmic-moment majorant. -/
noncomputable def characteristicLogMajorant (t u : ℝ) : ℝ :=
  (Set.Ico 0 (1 / t)).indicator (fun _u : ℝ => 256 * t) u +
    (Set.Ico (1 / t) 1).indicator (fun u : ℝ => 256 / u) u +
    (Set.Ici 1).indicator (fun u : ℝ => 2 / u ^ 3) u

lemma integrableOn_two_div_sq {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => 2 / u ^ 2) (Set.Ioi c) := by
  have hmajor : IntegrableOn (fun u : ℝ => 2 * u ^ (-2 : ℝ)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc).const_mul 2
  apply hmajor.congr_fun _ measurableSet_Ioi
  intro u hu
  have hu0 : 0 < u := hc.trans hu
  have hrpow : u ^ (-2 : ℝ) = 1 / u ^ 2 := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hu0.le,
      one_div]
    have hpow : u ^ (2 : ℝ) = u ^ (2 : ℕ) := Real.rpow_natCast u 2
    rw [hpow]
  change 2 * u ^ (-2 : ℝ) = 2 / u ^ 2
  rw [hrpow]
  ring

lemma integral_two_div_sq {c : ℝ} (hc : 0 < c) :
    (∫ u in Set.Ioi c, 2 / u ^ 2) = 2 / c := by
  have heq : (∫ u in Set.Ioi c, 2 / u ^ 2) =
      ∫ u in Set.Ioi c, 2 * u ^ (-2 : ℝ) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hc.trans hu
    have hrpow : u ^ (-2 : ℝ) = 1 / u ^ 2 := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hu0.le,
        one_div]
      have hpow : u ^ (2 : ℝ) = u ^ (2 : ℕ) := Real.rpow_natCast u 2
      rw [hpow]
    change 2 / u ^ 2 = 2 * u ^ (-2 : ℝ)
    rw [hrpow]
    ring
  rw [heq, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hc]
  have hrpow : c ^ (-2 + 1 : ℝ) = 1 / c := by
    rw [show (-2 + 1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg_one,
      one_div]
  rw [hrpow]
  field_simp [hc.ne']
  ring

lemma integrable_indicator_of_compact {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) : Integrable ((Set.Ico a b).indicator f) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ico
  exact (hf.integrableOn_compact isCompact_Icc).mono_set
    Set.Ico_subset_Icc_self

lemma integrable_characteristicAbsMajorant (t : ℝ) :
    IntegrableOn (characteristicAbsMajorant t) (Set.Ioi 0) := by
  unfold characteristicAbsMajorant
  have h1 : Integrable ((Set.Ico 0 (1 / t)).indicator (fun u : ℝ => 256 * t * u)) :=
    integrable_indicator_of_compact (by fun_prop)
  have h2 : Integrable ((Set.Ico (1 / t) 1).indicator (fun _u : ℝ => (256 : ℝ))) :=
    integrable_indicator_of_compact continuousOn_const
  have h3 : Integrable ((Set.Ici 1).indicator (fun u : ℝ => 2 / u ^ 2)) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ici
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_two_div_sq zero_lt_one
  exact (h1.integrableOn.add h2.integrableOn).add h3.integrableOn

lemma integrable_characteristicLogMajorant {t : ℝ} (ht : 0 < t) :
    IntegrableOn (characteristicLogMajorant t) (Set.Ioi 0) := by
  have ht0 : 0 < t := ht
  unfold characteristicLogMajorant
  have h1 : Integrable ((Set.Ico 0 (1 / t)).indicator (fun _u : ℝ => 256 * t)) :=
    integrable_indicator_of_compact continuousOn_const
  have h2 : Integrable ((Set.Ico (1 / t) 1).indicator (fun u : ℝ => 256 / u)) := by
    apply integrable_indicator_of_compact
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro u hu
    have hu0 : 0 < u := by
      have ht : 0 < t := by positivity
      exact (div_pos (by norm_num) ht0).trans_le hu.1
    exact hu0.ne'
  have h3 : Integrable ((Set.Ici 1).indicator (fun u : ℝ => 2 / u ^ 3)) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ici
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_two_div_cube zero_lt_one
  exact (h1.integrableOn.add h2.integrableOn).add h3.integrableOn

lemma integral_characteristicAbsMajorant {t : ℝ} (ht : 1 ≤ t) :
    (∫ u in Set.Ioi 0, characteristicAbsMajorant t u) =
      128 / t + 256 * (1 - 1 / t) + 2 := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hinter0 : Set.Ioi 0 ∩ Set.Ico 0 (1 / t) = Set.Ioo 0 (1 / t) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ico, Set.mem_Ioo]
    constructor
    · intro h
      exact ⟨h.1, h.2.2⟩
    · intro h
      exact ⟨h.1, ⟨h.1.le, h.2⟩⟩
  have hsub1 : Set.Ico (1 / t) 1 ⊆ Set.Ioi 0 := by
    intro u hu
    exact (div_pos (by norm_num) ht0).trans_le hu.1
  have hsub2 : Set.Ici (1 : ℝ) ⊆ Set.Ioi 0 := by
    intro u hu
    exact zero_lt_one.trans_le (show 1 ≤ u from hu)
  have h1i : IntegrableOn ((Set.Ico 0 (1 / t)).indicator (fun u : ℝ => 256 * t * u))
      (Set.Ioi 0) := (integrable_indicator_of_compact (by fun_prop)).integrableOn
  have h2i : IntegrableOn ((Set.Ico (1 / t) 1).indicator (fun _u : ℝ => (256 : ℝ)))
      (Set.Ioi 0) := (integrable_indicator_of_compact continuousOn_const).integrableOn
  have h3i : IntegrableOn ((Set.Ici 1).indicator (fun u : ℝ => 2 / u ^ 2))
      (Set.Ioi 0) := by
    apply Integrable.integrableOn
    apply IntegrableOn.integrable_indicator _ measurableSet_Ici
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_two_div_sq zero_lt_one
  have h1 : (∫ u in Set.Ioi 0, (Set.Ico 0 (1 / t)).indicator
      (fun u : ℝ => 256 * t * u) u) = 128 / t := by
    rw [setIntegral_indicator measurableSet_Ico, hinter0,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity : 0 ≤ 1 / t),
      intervalIntegral.integral_const_mul, integral_id]
    field_simp [ht0.ne']
    ring
  have h2 : (∫ u in Set.Ioi 0, (Set.Ico (1 / t) 1).indicator
      (fun _u : ℝ => (256 : ℝ)) u) = 256 * (1 - 1 / t) := by
    rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub1,
      integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ((div_le_iff₀ ht0).2 (by nlinarith)),
      intervalIntegral.integral_const]
    simp [measureReal_def] <;> ring
  have h3 : (∫ u in Set.Ioi 0, (Set.Ici 1).indicator
      (fun u : ℝ => 2 / u ^ 2) u) = 2 := by
    rw [setIntegral_indicator measurableSet_Ici, Set.inter_eq_right.mpr hsub2,
      integral_Ici_eq_integral_Ioi, integral_two_div_sq zero_lt_one]
    norm_num
  unfold characteristicAbsMajorant
  calc
    _ = (∫ u in Set.Ioi 0, (Set.Ico 0 (1 / t)).indicator (fun u : ℝ => 256 * t * u) u +
          (Set.Ico (1 / t) 1).indicator (fun _u : ℝ => (256 : ℝ)) u) +
        ∫ u in Set.Ioi 0, (Set.Ici 1).indicator (fun u : ℝ => 2 / u ^ 2) u := by
      simpa only [Pi.add_apply] using integral_add (h1i.add h2i) h3i
    _ = 128 / t + 256 * (1 - 1 / t) + 2 := by
      rw [integral_add h1i h2i, h1, h2, h3] <;> ring

lemma integral_characteristicLogMajorant {t : ℝ} (ht : 1 ≤ t) :
    (∫ u in Set.Ioi 0, characteristicLogMajorant t u) =
      257 + 256 * Real.log t := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hinter0 : Set.Ioi 0 ∩ Set.Ico 0 (1 / t) = Set.Ioo 0 (1 / t) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ico, Set.mem_Ioo]
    constructor
    · intro h
      exact ⟨h.1, h.2.2⟩
    · intro h
      exact ⟨h.1, ⟨h.1.le, h.2⟩⟩
  have hsub1 : Set.Ico (1 / t) 1 ⊆ Set.Ioi 0 := by
    intro u hu
    exact (div_pos (by norm_num) ht0).trans_le hu.1
  have hsub2 : Set.Ici (1 : ℝ) ⊆ Set.Ioi 0 := by
    intro u hu
    exact zero_lt_one.trans_le (show 1 ≤ u from hu)
  have h1i : IntegrableOn ((Set.Ico 0 (1 / t)).indicator (fun _u : ℝ => 256 * t))
      (Set.Ioi 0) := (integrable_indicator_of_compact continuousOn_const).integrableOn
  have h2i : IntegrableOn ((Set.Ico (1 / t) 1).indicator (fun u : ℝ => 256 / u))
      (Set.Ioi 0) := by
    apply (integrable_indicator_of_compact (f := fun u : ℝ => 256 / u) ?_).integrableOn
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro u hu
    have hu0 : 0 < u := (div_pos (by norm_num) ht0).trans_le hu.1
    exact hu0.ne'
  have h3i : IntegrableOn ((Set.Ici 1).indicator (fun u : ℝ => 2 / u ^ 3))
      (Set.Ioi 0) := by
    apply Integrable.integrableOn
    apply IntegrableOn.integrable_indicator _ measurableSet_Ici
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_two_div_cube zero_lt_one
  have h1 : (∫ u in Set.Ioi 0, (Set.Ico 0 (1 / t)).indicator
      (fun _u : ℝ => 256 * t) u) = 256 := by
    rw [setIntegral_indicator measurableSet_Ico, hinter0,
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity : 0 ≤ 1 / t),
      intervalIntegral.integral_const]
    simp [measureReal_def] <;> field_simp [ht0.ne'] <;> ring
  have h2 : (∫ u in Set.Ioi 0, (Set.Ico (1 / t) 1).indicator
      (fun u : ℝ => 256 / u) u) = 256 * Real.log t := by
    rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub1,
      integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ((div_le_iff₀ ht0).2 (by nlinarith))]
    have hform : (fun u : ℝ => 256 / u) = fun u => (256 : ℝ) * u⁻¹ := by
      funext u
      ring
    rw [hform, intervalIntegral.integral_const_mul,
      integral_inv_of_pos (by positivity) zero_lt_one]
    have harg : 1 / (1 / t) = t := by field_simp [ht0.ne']
    rw [harg]
  have h3 : (∫ u in Set.Ioi 0, (Set.Ici 1).indicator
      (fun u : ℝ => 2 / u ^ 3) u) = 1 := by
    rw [setIntegral_indicator measurableSet_Ici, Set.inter_eq_right.mpr hsub2,
      integral_Ici_eq_integral_Ioi, integral_two_div_cube zero_lt_one]
    norm_num
  unfold characteristicLogMajorant
  calc
    _ = (∫ u in Set.Ioi 0, (Set.Ico 0 (1 / t)).indicator (fun _u : ℝ => 256 * t) u +
          (Set.Ico (1 / t) 1).indicator (fun u : ℝ => 256 / u) u) +
        ∫ u in Set.Ioi 0, (Set.Ici 1).indicator (fun u : ℝ => 2 / u ^ 3) u := by
      simpa only [Pi.add_apply] using integral_add (h1i.add h2i) h3i
    _ = 257 + 256 * Real.log t := by
      rw [integral_add h1i h2i, h1, h2, h3] <;> ring

lemma norm_characteristicSquareDifference_le_two (t u : ℝ) :
    ‖characteristicSquareDifference t u‖ ≤ 2 := by
  have hA : ‖besselJ 0 (PoissonMean.poissonArgument t u) ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    have h := norm_besselJZ_le_one (0 : ℤ) (PoissonMean.poissonArgument t u)
    have h0 := norm_nonneg (besselJ 0 (PoissonMean.poissonArgument t u))
    change ‖besselJ 0 (PoissonMean.poissonArgument t u)‖ ≤ 1 at h
    nlinarith
  have hB : ‖besselJ 0 (2 * t * u) ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    have h := norm_besselJZ_le_one (0 : ℤ) (2 * t * u)
    have h0 := norm_nonneg (besselJ 0 (2 * t * u))
    change ‖besselJ 0 (2 * t * u)‖ ≤ 1 at h
    nlinarith
  exact (norm_sub_le _ _).trans (by linarith)

lemma characteristicSquareDifference_le_near {t u : ℝ}
    (ht : 1 ≤ t) (hu : 0 < u) (huT : u < 1 / t) :
    ‖characteristicSquareDifference t u‖ ≤ 256 * (t * u ^ 3) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hu1 : u ≤ 1 := by
    have hT : 1 / t ≤ 1 := (div_le_iff₀ ht0).2 (by nlinarith)
    exact (huT.trans_le hT).le
  have hdiff := PoissonMean.norm_besselJ_zero_sq_sub_poissonArgument_le ht0 hu hu1
  have hden : 1 ≤ 1 + t * u := by nlinarith [mul_pos ht0 hu]
  have hmin : 256 * min (t * u ^ 3) 1 / (1 + t * u) ≤ 256 * (t * u ^ 3) := by
    calc
      _ ≤ 256 * min (t * u ^ 3) 1 := div_le_self (by positivity) hden
      _ ≤ _ := by gcongr; exact min_le_left _ _
  exact hdiff.trans hmin

lemma characteristicSquareDifference_le_middle {t u : ℝ}
    (ht : 1 ≤ t) (hu : 0 < u) (hu1 : u ≤ 1) (huT : 1 / t ≤ u) :
    ‖characteristicSquareDifference t u‖ ≤ 256 * u ^ 2 := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hdiff := PoissonMean.norm_besselJ_zero_sq_sub_poissonArgument_le ht0 hu hu1
  have htu : 1 ≤ t * u := by
    have h := mul_le_mul_of_nonneg_left huT ht0.le
    rw [mul_one_div_cancel ht0.ne'] at h
    exact h
  have hmin : min (t * u ^ 3) 1 / (1 + t * u) ≤ u ^ 2 := by
    by_cases hcube : t * u ^ 3 ≤ 1
    · rw [min_eq_left hcube]
      calc
        (t * u ^ 3) / (1 + t * u) ≤ (t * u ^ 3) / (t * u) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith [mul_pos ht0 hu]
        _ = u ^ 2 := by field_simp [ht0.ne', hu.ne'] <;> ring
    · have hcube' : 1 ≤ t * u ^ 3 := le_of_not_ge hcube
      rw [min_eq_right hcube']
      calc
        (1 : ℝ) / (1 + t * u) ≤ 1 / (t * u) := by
          apply div_le_div_of_nonneg_left zero_le_one (by positivity)
          nlinarith [mul_pos ht0 hu]
        _ ≤ u ^ 2 := by
          apply (div_le_iff₀ (mul_pos ht0 hu)).2
          nlinarith
  exact hdiff.trans (by
    simpa only [mul_div_assoc] using
      (mul_le_mul_of_nonneg_left hmin (show (0 : ℝ) ≤ 256 by norm_num)))

lemma characteristicAbsError_le_majorant {t u : ℝ}
    (ht : 1 ≤ t) (hu : 0 < u) : characteristicAbsError t u ≤ characteristicAbsMajorant t u := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hT1 : 1 / t ≤ 1 := (div_le_iff₀ ht0).2 (by nlinarith)
  by_cases huT : u < 1 / t
  · have h1 : u ∈ Set.Ico 0 (1 / t) := ⟨hu.le, huT⟩
    have hnot2 : ¬1 / t ≤ u := not_le_of_gt huT
    have h2 : u ∉ Set.Ico (1 / t) 1 := by
        intro hmem
        exact hnot2 hmem.1
    have hnot3 : ¬1 ≤ u := not_le_of_gt (huT.trans_le hT1)
    have h3 : u ∉ Set.Ici 1 := by
        intro hmem
        exact hnot3 hmem
    have hbound := characteristicSquareDifference_le_near ht hu huT
    simp only [characteristicAbsMajorant, Set.indicator_of_mem h1,
      Set.indicator_of_notMem h2, Set.indicator_of_notMem h3, add_zero]
    unfold characteristicAbsError
    calc
      ‖characteristicSquareDifference t u‖ / u ^ 2 ≤
          (256 * (t * u ^ 3)) / u ^ 2 := div_le_div_of_nonneg_right hbound (sq_nonneg _)
      _ = 256 * t * u := by field_simp [hu.ne'] <;> ring
  · by_cases hu1 : u < 1
    · have hnot1 : ¬u < 1 / t := not_lt_of_ge (not_lt.mp huT)
      have h1 : u ∉ Set.Ico 0 (1 / t) := by
        intro hmem
        exact hnot1 hmem.2
      have h2 : u ∈ Set.Ico (1 / t) 1 := ⟨not_lt.mp huT, hu1⟩
      have h3 : u ∉ Set.Ici 1 := by
        intro hmem
        exact (not_le_of_gt hu1) hmem
      have hbound := characteristicSquareDifference_le_middle ht hu hu1.le (not_lt.mp huT)
      simp only [characteristicAbsMajorant, Set.indicator_of_notMem h1,
        Set.indicator_of_mem h2, Set.indicator_of_notMem h3, add_zero, zero_add]
      unfold characteristicAbsError
      calc
        ‖characteristicSquareDifference t u‖ / u ^ 2 ≤
            (256 * u ^ 2) / u ^ 2 := div_le_div_of_nonneg_right hbound (sq_nonneg _)
        _ = 256 := by field_simp [hu.ne']
    · have hnot1 : ¬u < 1 / t := not_lt_of_ge (hT1.trans (not_lt.mp hu1))
      have h1 : u ∉ Set.Ico 0 (1 / t) := by
        intro hmem
        exact hnot1 hmem.2
      have h2 : u ∉ Set.Ico (1 / t) 1 := by
        intro hmem
        exact hu1 hmem.2
      have h3 : u ∈ Set.Ici 1 := not_lt.mp hu1
      simp only [characteristicAbsMajorant, Set.indicator_of_notMem h1,
        Set.indicator_of_notMem h2, Set.indicator_of_mem h3, zero_add]
      unfold characteristicAbsError
      exact div_le_div_of_nonneg_right (norm_characteristicSquareDifference_le_two t u)
        (sq_nonneg _)

lemma characteristicLogError_le_majorant {t u : ℝ}
    (ht : 1 ≤ t) (hu : 0 < u) : characteristicLogError t u ≤ characteristicLogMajorant t u := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hT1 : 1 / t ≤ 1 := (div_le_iff₀ ht0).2 (by nlinarith)
  by_cases huT : u < 1 / t
  · have h1 : u ∈ Set.Ico 0 (1 / t) := ⟨hu.le, huT⟩
    have hnot2 : ¬1 / t ≤ u := not_le_of_gt huT
    have h2 : u ∉ Set.Ico (1 / t) 1 := by
        intro hmem
        exact hnot2 hmem.1
    have hnot3 : ¬1 ≤ u := not_le_of_gt (huT.trans_le hT1)
    have h3 : u ∉ Set.Ici 1 := by
        intro hmem
        exact hnot3 hmem
    have hbound := characteristicSquareDifference_le_near ht hu huT
    simp only [characteristicLogMajorant, Set.indicator_of_mem h1,
      Set.indicator_of_notMem h2, Set.indicator_of_notMem h3, add_zero]
    unfold characteristicLogError
    calc
      ‖characteristicSquareDifference t u‖ / u ^ 3 ≤
          (256 * (t * u ^ 3)) / u ^ 3 := div_le_div_of_nonneg_right hbound (by positivity)
      _ = 256 * t := by field_simp [hu.ne']
  · by_cases hu1 : u < 1
    · have hnot1 : ¬u < 1 / t := not_lt_of_ge (not_lt.mp huT)
      have h1 : u ∉ Set.Ico 0 (1 / t) := by
        intro hmem
        exact hnot1 hmem.2
      have h2 : u ∈ Set.Ico (1 / t) 1 := ⟨not_lt.mp huT, hu1⟩
      have h3 : u ∉ Set.Ici 1 := by
        intro hmem
        exact (not_le_of_gt hu1) hmem
      have hbound := characteristicSquareDifference_le_middle ht hu hu1.le (not_lt.mp huT)
      simp only [characteristicLogMajorant, Set.indicator_of_notMem h1,
        Set.indicator_of_mem h2, Set.indicator_of_notMem h3, add_zero, zero_add]
      unfold characteristicLogError
      calc
        ‖characteristicSquareDifference t u‖ / u ^ 3 ≤
            (256 * u ^ 2) / u ^ 3 := div_le_div_of_nonneg_right hbound (by positivity)
        _ = 256 / u := by field_simp [hu.ne'] <;> ring
    · have hnot1 : ¬u < 1 / t := not_lt_of_ge (hT1.trans (not_lt.mp hu1))
      have h1 : u ∉ Set.Ico 0 (1 / t) := by
        intro hmem
        exact hnot1 hmem.2
      have h2 : u ∉ Set.Ico (1 / t) 1 := by
        intro hmem
        exact hu1 hmem.2
      have h3 : u ∈ Set.Ici 1 := not_lt.mp hu1
      simp only [characteristicLogMajorant, Set.indicator_of_notMem h1,
        Set.indicator_of_notMem h2, Set.indicator_of_mem h3, zero_add]
      unfold characteristicLogError
      exact div_le_div_of_nonneg_right (norm_characteristicSquareDifference_le_two t u)
        (by positivity)

lemma measurable_characteristicSquareDifference (t : ℝ) :
    Measurable (characteristicSquareDifference t) := by
  have hJ : Continuous (besselJ 0) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_besselJ_zero x).continuousAt
  have harg : Continuous (PoissonMean.poissonArgument t) := by
    unfold PoissonMean.poissonArgument
    fun_prop
  have hlin : Continuous (fun u : ℝ => 2 * t * u) := by fun_prop
  unfold characteristicSquareDifference
  exact ((hJ.comp harg).pow 2).sub ((hJ.comp hlin).pow 2) |>.measurable

lemma integrableOn_characteristicAbsError {t : ℝ} (ht : 1 ≤ t) :
    IntegrableOn (characteristicAbsError t) (Set.Ioi 0) := by
  have hmeas : Measurable (characteristicAbsError t) := by
    unfold characteristicAbsError
    exact (measurable_characteristicSquareDifference t).norm.div (by fun_prop)
  apply Integrable.mono' (integrable_characteristicAbsMajorant t) hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change ‖characteristicAbsError t u‖ ≤ characteristicAbsMajorant t u
  unfold characteristicAbsError
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (sq_nonneg _))]
  exact characteristicAbsError_le_majorant ht hu

lemma integrableOn_characteristicLogError {t : ℝ} (ht : 1 ≤ t) :
    IntegrableOn (characteristicLogError t) (Set.Ioi 0) := by
  have hmeas : Measurable (characteristicLogError t) := by
    unfold characteristicLogError
    exact (measurable_characteristicSquareDifference t).norm.div (by fun_prop)
  apply Integrable.mono' (integrable_characteristicLogMajorant (zero_lt_one.trans_le ht)) hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  change ‖characteristicLogError t u‖ ≤ characteristicLogMajorant t u
  have hu0 : 0 < u := hu
  unfold characteristicLogError
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (by positivity))]
  exact characteristicLogError_le_majorant ht hu

lemma integral_characteristicAbsError_le {t : ℝ} (ht : 1 ≤ t) :
    (∫ u in Set.Ioi 0, characteristicAbsError t u) ≤ 386 := by
  calc
    (∫ u in Set.Ioi 0, characteristicAbsError t u) ≤
        ∫ u in Set.Ioi 0, characteristicAbsMajorant t u := by
      apply integral_mono_ae (integrableOn_characteristicAbsError ht)
        (integrable_characteristicAbsMajorant t)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact characteristicAbsError_le_majorant ht hu
    _ = 128 / t + 256 * (1 - 1 / t) + 2 := integral_characteristicAbsMajorant ht
    _ ≤ 386 := by
      have ht0 : 0 < t := zero_lt_one.trans_le ht
      have hi : 1 / t ≤ 1 := (div_le_iff₀ ht0).2 (by nlinarith)
      have h128 : 128 / t ≤ 128 := (div_le_iff₀ ht0).2 (by nlinarith)
      have hnon : 0 ≤ 1 / t := by positivity
      have h256 : 256 * (1 - 1 / t) ≤ 256 := by
        calc
          256 * (1 - 1 / t) ≤ 256 * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
          _ = 256 := by ring
      nlinarith

lemma integral_characteristicLogError_le {t : ℝ} (ht : 1 ≤ t) :
    (∫ u in Set.Ioi 0, characteristicLogError t u) ≤ 257 + 256 * Real.log t := by
  calc
    (∫ u in Set.Ioi 0, characteristicLogError t u) ≤
        ∫ u in Set.Ioi 0, characteristicLogMajorant t u := by
      apply integral_mono_ae (integrableOn_characteristicLogError ht)
        (integrable_characteristicLogMajorant (zero_lt_one.trans_le ht))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact characteristicLogError_le_majorant ht hu
    _ = 257 + 256 * Real.log t := integral_characteristicLogMajorant ht

end LargestTypicalDegrees
