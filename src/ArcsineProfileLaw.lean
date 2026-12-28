import ArcsineRoundedLaw

open scoped BigOperators Topology
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees.RandomizedRounding

theorem isBounded_uIoc_aux (a b : ℝ) : Bornology.IsBounded (Set.uIoc a b) := by
  apply (Metric.isBounded_Icc (min a b) (max a b)).subset
  intro x hx
  exact Set.uIoc_subset_uIcc hx

theorem integrableOn_of_measurable_bound_on
    {s : Set (ℝ × ℝ)} (hs : Bornology.IsBounded s) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) : IntegrableOn f s := by
  apply Measure.integrableOn_of_bounded hs.measure_lt_top.ne hf.aestronglyMeasurable
  exact Eventually.of_forall hC

/-- The non-strict survival function of `2*t*cos A`, with `A` uniform on
`[0,π]`, is exactly the extended arcsine density. -/
theorem angleAverage_survival {t : ℝ} (ht : 0 < t) (y : ℝ) :
    angleAverage (fun a => if y ≤ 2 * t * Real.cos a then 1 else 0) =
      arcsineDensity (y / t) := by
  by_cases hlo : y / t ≤ -2
  · have hy : y ≤ -2 * t := (div_le_iff₀ ht).mp hlo
    calc
      _ = angleAverage (fun _ => 1) := by
        congr 1
        funext a
        have hc := Real.neg_one_le_cos a
        have hy' : y ≤ 2 * t * Real.cos a := by nlinarith
        simp [hy']
      _ = 1 := angleAverage_const 1
      _ = arcsineDensity (y / t) := (arcsineDensity_of_le_neg_two hlo).symm
  by_cases hhi : 2 ≤ y / t
  · have hy : 2 * t ≤ y := (le_div_iff₀ ht).mp hhi
    have hInt : (∫ a in 0..Real.pi,
        if y ≤ 2 * t * Real.cos a then (1 : ℝ) else 0) = 0 := by
      calc
        _ = ∫ _a in 0..Real.pi, (0 : ℝ) := by
          apply integral_congr_uIoo
          intro a ha
          rw [Set.uIoo_of_le Real.pi_pos.le] at ha
          have hcos : Real.cos a < 1 := by
            have h := Real.cos_lt_cos_of_nonneg_of_le_pi
              (x := (0 : ℝ)) (y := a) (le_refl 0) ha.2.le ha.1
            simpa using h
          have hnot : ¬ y ≤ 2 * t * Real.cos a := by nlinarith
          simp [hnot]
        _ = 0 := integral_zero
    unfold angleAverage
    rw [hInt, arcsineDensity_of_two_le hhi]
    ring
  · have hlo' : -2 < y / t := lt_of_not_ge hlo
    have hhi' : y / t < 2 := lt_of_not_ge hhi
    let u : ℝ := y / (2 * t)
    let α : ℝ := Real.arccos u
    have hu_eq : u = (y / t) / 2 := by
      dsimp [u]
      field_simp [ht.ne']
    have hu1 : -1 ≤ u := by rw [hu_eq]; linarith
    have hu2 : u ≤ 1 := by rw [hu_eq]; linarith
    have hα0 : 0 ≤ α := Real.arccos_nonneg _
    have hαπ : α ≤ Real.pi := Real.arccos_le_pi _
    have hcosα : Real.cos α = u := Real.cos_arccos hu1 hu2
    have hiff (a : ℝ) (ha : a ∈ Set.Icc 0 Real.pi) :
        (y ≤ 2 * t * Real.cos a) ↔ a ≤ α := by
      constructor
      · intro hy
        by_contra hna
        have hαa : α < a := lt_of_not_ge hna
        have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hα0 ha.2 hαa
        rw [hcosα] at hc
        have hyu : y = 2 * t * u := by
          dsimp [u]
          field_simp [ht.ne']
        nlinarith
      · intro haα
        have hc := Real.cos_le_cos_of_nonneg_of_le_pi ha.1 hαπ haα
        rw [hcosα] at hc
        have hyu : y = 2 * t * u := by
          dsimp [u]
          field_simp [ht.ne']
        nlinarith
    have hInt : (∫ a in 0..Real.pi,
        if y ≤ 2 * t * Real.cos a then (1 : ℝ) else 0) = α := by
      calc
        _ = ∫ a in 0..Real.pi, {a | a ≤ α}.indicator (fun _ => (1 : ℝ)) a := by
          apply integral_congr
          intro a ha
          have haIcc : a ∈ Set.Icc 0 Real.pi := by
            simpa [Set.uIcc_of_le Real.pi_pos.le] using ha
          simp only [Set.indicator, Set.mem_ofPred_eq]
          by_cases h : a ≤ α
          · rw [if_pos h, if_pos ((hiff a haIcc).mpr h)]
          · rw [if_neg h, if_neg (fun hy => h ((hiff a haIcc).mp hy))]
        _ = ∫ _a in 0..α, (1 : ℝ) := intervalIntegral.integral_indicator ⟨hα0, hαπ⟩
        _ = α := by simp
    unfold angleAverage
    rw [hInt, arcsineDensity_of_mem_Ioo ⟨hlo', hhi'⟩]
    dsimp only [α]
    rw [hu_eq]
    ring

/-- The first difference of positive parts over a unit interval is the
integral of the non-strict survival indicator. -/
theorem posPart_diff_eq_integral_survival (x i : ℝ) :
    max (x - i) 0 - max (x - (i + 1)) 0 =
      ∫ y in i..(i + 1), if y ≤ x then (1 : ℝ) else 0 := by
  by_cases hxi : x < i
  · have hxi1 : x < i + 1 := by linarith
    rw [max_eq_right (by linarith : x - i ≤ 0),
      max_eq_right (by linarith : x - (i + 1) ≤ 0)]
    simp only [sub_self]
    symm
    apply integral_zero_ae
    filter_upwards [] with y
    intro hy
    rw [Set.uIoc_of_le (by linarith : i ≤ i + 1)] at hy
    have hyIcc : y ∈ Set.Icc i (i + 1) := ⟨hy.1.le, hy.2⟩
    simp [show ¬ y ≤ x by linarith [hyIcc.1]]
  by_cases hxi1 : x ≤ i + 1
  · have hix : i ≤ x := le_of_not_gt hxi
    rw [max_eq_left (by linarith : 0 ≤ x - i),
      max_eq_right (by linarith : x - (i + 1) ≤ 0), sub_zero]
    change _ = ∫ y in i..(i + 1), {y | y ≤ x}.indicator (fun _ => (1 : ℝ)) y
    rw [intervalIntegral.integral_indicator ⟨hix, hxi1⟩]
    simp
  · have hx : i + 1 ≤ x := (lt_of_not_ge hxi1).le
    have hix : i ≤ x := by linarith
    rw [max_eq_left (by linarith : 0 ≤ x - i),
      max_eq_left (by linarith : 0 ≤ x - (i + 1))]
    calc
      _ = ∫ _y in i..(i + 1), (1 : ℝ) := by simp
      _ = _ := by
        apply integral_congr
        intro y hy
        have hyIcc : y ∈ Set.Icc i (i + 1) := by
          simpa [Set.uIcc_of_le (by linarith : i ≤ i + 1)] using hy
        simp [show y ≤ x by linarith [hyIcc.2]]

/-- Fubini for the bounded cosine survival indicator. -/
theorem integral_survival_swap (t i : ℝ) :
    (∫ a in 0..Real.pi, ∫ y in i..(i + 1),
      if y ≤ 2 * t * Real.cos a then (1 : ℝ) else 0) =
    ∫ y in i..(i + 1), ∫ a in 0..Real.pi,
      if y ≤ 2 * t * Real.cos a then (1 : ℝ) else 0 := by
  apply intervalIntegral_intervalIntegral_swap
  let F : ℝ × ℝ → ℝ := fun p => if p.2 ≤ 2 * t * Real.cos p.1 then 1 else 0
  have hmeas : Measurable F := by
    apply Measurable.ite
    · exact measurableSet_le measurable_snd
        (measurable_const.mul (Real.measurable_cos.comp measurable_fst))
    · exact measurable_const
    · exact measurable_const
  have hb : Bornology.IsBounded (Set.uIoc (0 : ℝ) Real.pi ×ˢ Set.uIoc i (i + 1)) :=
    Bornology.isBounded_prod.mpr (Or.inr (Or.inr ⟨isBounded_uIoc_aux _ _, isBounded_uIoc_aux _ _⟩))
  exact integrableOn_of_measurable_bound_on hb hmeas (C := 1) (by
    intro p
    change ‖F p‖ ≤ 1
    dsimp [F]
    split_ifs <;> simp)

/-- The tail profile of the actual arcsine-rounded law is the accepted unit-cell
smoothed arcsine profile. -/
theorem profile_arcsineRoundedLaw {t : ℝ} (ht : 0 < t) (i : ℤ) :
    profile (arcsineRoundedLaw t) i = smoothedArcsine t i := by
  rw [profile_eq_expect_posPart_firstDiff, expect_arcsineRoundedLaw]
  have hconditional (a : ℝ) :
      expect (roundLaw (2 * t * Real.cos a)) (fun z =>
        max ((z : ℝ) - (i : ℝ)) 0 - max ((z : ℝ) - ((i + 1 : ℤ) : ℝ)) 0) =
      max (2 * t * Real.cos a - (i : ℝ)) 0 -
        max (2 * t * Real.cos a - ((i + 1 : ℤ) : ℝ)) 0 := by
    rw [expect_sub, expect_roundLaw_posPart_sub, expect_roundLaw_posPart_sub]
  simp_rw [hconditional]
  have hdiff (a : ℝ) :
      max (2 * t * Real.cos a - (i : ℝ)) 0 -
        max (2 * t * Real.cos a - ((i + 1 : ℤ) : ℝ)) 0 =
      ∫ y in (i : ℝ)..((i : ℝ) + 1),
        if y ≤ 2 * t * Real.cos a then (1 : ℝ) else 0 := by
    convert posPart_diff_eq_integral_survival (2 * t * Real.cos a) (i : ℝ) using 1 <;>
      push_cast <;> ring
  simp_rw [hdiff]
  unfold angleAverage smoothedArcsine
  rw [integral_survival_swap]
  rw [← intervalIntegral.integral_const_mul]
  apply integral_congr
  intro y hy
  exact angleAverage_survival ht y

end LargestTypicalDegrees.RandomizedRounding
