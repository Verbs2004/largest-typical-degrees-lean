import ArcsineNearMaximizerAlgebra
import ArcsineIrrational

/-!
# Strict decrease of the actual arcsine window means

On the non-vacuum range `0 < m_{a,h} < h`, the window means are strictly
decreasing.  This is the injectivity input for the exceptional-residual count.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- A window beginning to the right of the real support has zero mass. -/
theorem arcsineWindowMean_eq_zero_of_two_mul_le_start {t : ℝ} (ht : 0 < t)
    {h : ℕ} {a : ℤ} (ha : 2 * t ≤ (a : ℝ)) : arcsineWindowMean t h a = 0 := by
  rw [arcsineWindowMean_eq_integral]
  calc
    _ = ∫ _y in (a : ℝ)..((a : ℝ) + (h : ℝ)), (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro y hy
      have hy' : y ∈ Set.Icc (a : ℝ) ((a : ℝ) + (h : ℝ)) := by
        have hh : (a : ℝ) ≤ (a : ℝ) + (h : ℝ) := by
          have : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
          linarith
        simpa [Set.uIcc_of_le hh] using hy
      apply arcsineDensity_of_two_le
      rw [le_div_iff₀ ht]
      exact ha.trans hy'.1
    _ = 0 := by simp

/-- A window ending to the left of the real support has mass exactly `h`. -/
theorem arcsineWindowMean_eq_of_end_le_neg_two_mul {t : ℝ} (ht : 0 < t)
    {h : ℕ} {a : ℤ} (ha : (a : ℝ) + (h : ℝ) ≤ -2 * t) :
    arcsineWindowMean t h a = (h : ℝ) := by
  rw [arcsineWindowMean_eq_integral]
  calc
    _ = ∫ _y in (a : ℝ)..((a : ℝ) + (h : ℝ)), (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro y hy
      have hy' : y ∈ Set.Icc (a : ℝ) ((a : ℝ) + (h : ℝ)) := by
        have hh : (a : ℝ) ≤ (a : ℝ) + (h : ℝ) := by
          have : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
          linarith
        simpa [Set.uIcc_of_le hh] using hy
      apply arcsineDensity_of_le_neg_two
      rw [div_le_iff₀ ht]
      linarith [hy'.2]
    _ = (h : ℝ) := by simp

/-- Nonzero window mass forces the window start to lie left of the right
endpoint. -/
theorem start_lt_two_mul_of_arcsineWindowMean_pos {t : ℝ} (ht : 0 < t)
    {h : ℕ} {a : ℤ} (ha : 0 < arcsineWindowMean t h a) : (a : ℝ) < 2 * t := by
  by_contra hn
  have hz := arcsineWindowMean_eq_zero_of_two_mul_le_start ht (h := h) (le_of_not_gt hn)
  rw [hz] at ha
  exact (lt_irrefl 0 ha)

/-- Window mass strictly below `h` forces the window end to lie right of the
left endpoint. -/
theorem neg_two_mul_lt_end_of_arcsineWindowMean_lt {t : ℝ} (ht : 0 < t)
    {h : ℕ} {a : ℤ} (ha : arcsineWindowMean t h a < (h : ℝ)) :
    -2 * t < (a : ℝ) + (h : ℝ) := by
  by_contra hn
  have he := arcsineWindowMean_eq_of_end_le_neg_two_mul ht (le_of_not_gt hn)
  rw [he] at ha
  exact (lt_irrefl _ ha)

/-- The scaled density strictly decreases at a pair which is not in a common
vacuum tail. -/
theorem arcsineDensity_strict_of_not_common_vacuum {x y : ℝ}
    (hxy : x < y) (hx : x < 2) (hy : -2 < y) :
    arcsineDensity y < arcsineDensity x := by
  by_cases hxleft : x ≤ -2
  · rw [arcsineDensity_of_le_neg_two hxleft]
    by_cases hyright : 2 ≤ y
    · rw [arcsineDensity_of_two_le hyright]
      norm_num
    · have hybulk : y ∈ Set.Ioo (-2) 2 := ⟨hy, lt_of_not_ge hyright⟩
      rw [arcsineDensity_of_mem_Ioo hybulk]
      have hlt : Real.arccos (y / 2) < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
      exact (div_lt_one Real.pi_pos).mpr hlt
  · have hxbulk : x ∈ Set.Ioo (-2) 2 := ⟨lt_of_not_ge hxleft, hx⟩
    by_cases hyright : 2 ≤ y
    · rw [arcsineDensity_of_two_le hyright, arcsineDensity_of_mem_Ioo hxbulk]
      have hpos : 0 < Real.arccos (x / 2) := Real.arccos_pos.mpr (by linarith)
      exact div_pos hpos Real.pi_pos
    · exact strictAntiOn_arcsineDensity hxbulk ⟨hy, lt_of_not_ge hyright⟩ hxy

/-- **Strict decrease on the non-vacuum range.**  No additional cutoff in `h`
is needed: a common left or right vacuum plateau is incompatible with the
strict interior hypothesis. -/
theorem strictAntiOn_arcsineWindowMean {t : ℝ} (ht : 0 < t) {h : ℕ} (hh : 0 < h) :
    StrictAntiOn (arcsineWindowMean t h)
      {a : ℤ | 0 < arcsineWindowMean t h a ∧ arcsineWindowMean t h a < (h : ℝ)} := by
  intro a ha b hb hab
  have haR : (a : ℝ) < 2 * t := start_lt_two_mul_of_arcsineWindowMean_pos ht ha.1
  have hbR : -2 * t < (b : ℝ) + (h : ℝ) :=
    neg_two_mul_lt_end_of_arcsineWindowMean_lt ht hb.2
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  let F : ℝ → ℝ := fun y => arcsineDensity (y / t)
  have hF : Continuous F := continuous_arcsineDensity.comp (continuous_id.div_const t)
  have hInt (u v : ℝ) : IntervalIntegrable F MeasureTheory.volume u v := hF.intervalIntegrable _ _
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hInt (a : ℝ) ((a : ℝ) + (h : ℝ))) (hInt ((a : ℝ) + (h : ℝ)) (b : ℝ))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hInt (a : ℝ) (b : ℝ)) (hInt (b : ℝ) ((b : ℝ) + (h : ℝ)))
  have hsplit3 := intervalIntegral.integral_add_adjacent_intervals
    (hInt (a : ℝ) ((a : ℝ) + (h : ℝ)))
    (hInt ((a : ℝ) + (h : ℝ)) ((b : ℝ) + (h : ℝ)))
  have hdiff : arcsineWindowMean t h a - arcsineWindowMean t h b =
      (∫ y in (a : ℝ)..(b : ℝ), F y) -
        ∫ y in ((a : ℝ) + (h : ℝ))..((b : ℝ) + (h : ℝ)), F y := by
    rw [arcsineWindowMean_eq_integral, arcsineWindowMean_eq_integral]
    change (∫ y in (a : ℝ)..((a : ℝ) + (h : ℝ)), F y) -
      (∫ y in (b : ℝ)..((b : ℝ) + (h : ℝ)), F y) = _
    linarith
  have hshift : (∫ y in (a : ℝ)..(b : ℝ), F (y + (h : ℝ))) =
      ∫ y in ((a : ℝ) + (h : ℝ))..((b : ℝ) + (h : ℝ)), F y :=
    intervalIntegral.integral_comp_add_right F (h : ℝ)
  let G : ℝ → ℝ := fun y => F y - F (y + (h : ℝ))
  have hGcont : Continuous G := hF.sub (hF.comp (continuous_id.add continuous_const))
  have hGnonneg : ∀ y ∈ Set.Ioc (a : ℝ) (b : ℝ), 0 ≤ G y := by
    intro y _
    dsimp [G, F]
    apply sub_nonneg.mpr
    apply antitone_arcsineDensity
    apply div_le_div_of_nonneg_right _ ht.le
    have hhR : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    linarith
  let L : ℝ := max (a : ℝ) (-2 * t - (h : ℝ))
  let U : ℝ := min (b : ℝ) (2 * t)
  have hLU : L < U := by
    dsimp [L, U]
    have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hbR' : -2 * t - (h : ℝ) < (b : ℝ) := by linarith
    exact max_lt (lt_min habR haR) (lt_min hbR' (by linarith))
  let c : ℝ := (L + U) / 2
  have hcL : L < c := by dsimp [c]; linarith
  have hcU : c < U := by dsimp [c]; linarith
  have hcab : c ∈ Set.Icc (a : ℝ) (b : ℝ) := by
    have hLa : (a : ℝ) ≤ L := le_max_left _ _
    have hUb : U ≤ (b : ℝ) := min_le_left _ _
    exact ⟨hLa.trans hcL.le, hcU.le.trans hUb⟩
  have hcright : c / t < 2 := by
    have hc : c < 2 * t := hcU.trans_le (min_le_right _ _)
    rw [div_lt_iff₀ ht]
    exact hc
  have hcleft : -2 < (c + (h : ℝ)) / t := by
    have hc : -2 * t < c + (h : ℝ) := by
      have hLc : -2 * t - (h : ℝ) ≤ L := le_max_right _ _
      linarith
    rw [lt_div_iff₀ ht]
    exact hc
  have hcxy : c / t < (c + (h : ℝ)) / t := by
    apply div_lt_div_of_pos_right _ ht
    have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    linarith
  have hcpos : 0 < G c := by
    dsimp [G, F]
    apply sub_pos.mpr
    exact arcsineDensity_strict_of_not_common_vacuum hcxy hcright hcleft
  have hpos : 0 < ∫ y in (a : ℝ)..(b : ℝ), G y :=
    intervalIntegral.integral_pos habR hGcont.continuousOn hGnonneg ⟨c, hcab, hcpos⟩
  have hdecomp : arcsineWindowMean t h a - arcsineWindowMean t h b =
      ∫ y in (a : ℝ)..(b : ℝ), G y := by
    rw [hdiff, ← hshift]
    have hshiftInt : IntervalIntegrable (fun y => F (y + (h : ℝ)))
        MeasureTheory.volume (a : ℝ) (b : ℝ) :=
      (hF.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
    exact (intervalIntegral.integral_sub (hInt _ _) hshiftInt).symm
  have hdiffpos : 0 < arcsineWindowMean t h a - arcsineWindowMean t h b := by
    rw [hdecomp]
    exact hpos
  linarith

end LargestTypicalDegrees
