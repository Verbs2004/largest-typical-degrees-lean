import ArcsineWindowMeans

/-!
# Reference-window and Riemann estimates for the arcsine profile

The estimates in this file concern the actual `arcsineWindowMean` and the
actual scaled arcsine samples.  They are deterministic finite-n bounds.  The
Riemann error is bounded by `h` rather than the paper's sharper `h/2`; this is
still of the order required for the weighted `O(J)` reference error.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- Reindex a consecutive integer sum as a sum over a natural-number range. -/
theorem sum_Ico_int_eq_sum_range (L : ℤ) (n : ℕ) (f : ℤ → ℝ) :
    (∑ a ∈ Finset.Ico L (L + (n : ℤ)), f a) =
      ∑ r ∈ Finset.range n, f (L + (r : ℤ)) := by
  apply Finset.sum_bij'
    (fun a _ => (a - L).toNat) (fun r _ => L + (r : ℤ))
  · intro a ha
    simp only [Finset.mem_Ico] at ha
    exact Finset.mem_range.mpr (by omega)
  · intro r hr
    simp only [Finset.mem_range] at hr
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro a ha
    simp only [Finset.mem_Ico] at ha
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  · intro r hr
    simp
  · intro a ha
    simp only [Finset.mem_Ico] at ha
    congr 1
    rw [Int.toNat_of_nonneg (by omega)]
    ring

/-- The shared rounding quadratic is continuous, including at integers. -/
theorem continuous_roundingQ : Continuous roundingQ := by
  change Continuous ExactEvaluations.periodicRoundingQ
  exact ExactEvaluations.continuous_periodicRoundingQ

/-- Finite-range reference-window comparison, specialized to the actual
arcsine window means and scaled arcsine endpoint samples. -/
theorem sum_range_abs_arcsineWindowMean_roundingQ_sub_le_sq
    {t : ℝ} (ht : 0 < t) (h n : ℕ) (L : ℤ) (hhn : h ≤ n) :
    (∑ r ∈ Finset.range n,
      |roundingQ (arcsineWindowMean t h (L + (r : ℤ))) -
        roundingQ ((h : ℝ) * arcsineDensity (((L + (r : ℤ) : ℤ) : ℝ) / t))|) ≤
      (h : ℝ) ^ 2 := by
  let p : ℕ → ℝ := fun r => arcsineDensity (((L + (r : ℤ) : ℤ) : ℝ) / t)
  let m : ℕ → ℝ := fun r => arcsineWindowMean t h (L + (r : ℤ))
  have hp : Antitone p := by
    intro a b hab
    apply antitone_arcsineDensity
    apply div_le_div_of_nonneg_right _ ht.le
    exact_mod_cast (show L + (a : ℤ) ≤ L + (b : ℤ) by omega)
  have hpnonneg : ∀ a, 0 ≤ p a := fun a => arcsineDensity_nonneg _
  have hp0 : p 0 ≤ 1 := arcsineDensity_le_one _
  have hm : ∀ a < n, (h : ℝ) * p (a + h) ≤ m a ∧
      m a ≤ (h : ℝ) * p a := by
    intro a _
    dsimp [p, m]
    convert arcsineWindowMean_endpoint_sandwich ht h (L + (a : ℤ)) using 1 <;>
      congr 3 <;> push_cast <;> ring
  exact sum_abs_roundingQ_window_sub_le_sq hp hpnonneg hp0 hhn (fun a ha => hm a ha)

/-- Symmetric integer-box form of the reference-window comparison. -/
theorem sum_Ico_abs_arcsineWindowMean_roundingQ_sub_le_sq
    {t : ℝ} (ht : 0 < t) (h n : ℕ) (hhn : h ≤ 2 * n) :
    (∑ a ∈ Finset.Ico (-(n : ℤ)) (n : ℤ),
      |roundingQ (arcsineWindowMean t h a) -
        roundingQ ((h : ℝ) * arcsineDensity ((a : ℝ) / t))|) ≤
      (h : ℝ) ^ 2 := by
  have hbox : (n : ℤ) = -(n : ℤ) + ((2 * n : ℕ) : ℤ) := by push_cast; ring
  have hIco : Finset.Ico (-(n : ℤ)) (n : ℤ) =
      Finset.Ico (-(n : ℤ)) (-(n : ℤ) + ((2 * n : ℕ) : ℤ)) :=
    congrArg (fun upper : ℤ => Finset.Ico (-(n : ℤ)) upper) hbox
  rw [hIco, sum_Ico_int_eq_sum_range]
  simpa only [neg_add_cancel_left] using
    sum_range_abs_arcsineWindowMean_roundingQ_sub_le_sq ht h (2 * n) (-(n : ℤ)) hhn

/-- Pointwise one-cell Riemann error.  The proof uses only monotonicity of the
scaled density and global 1-Lipschitz continuity of `roundingQ`. -/
theorem abs_scaledArcsineSample_sub_cellIntegral_le
    {t : ℝ} (ht : 0 < t) (h : ℕ) (a : ℤ) :
    |roundingQ ((h : ℝ) * arcsineDensity ((a : ℝ) / t)) -
        ∫ y in (a : ℝ)..((a : ℝ) + 1),
          roundingQ ((h : ℝ) * arcsineDensity (y / t))| ≤
      (h : ℝ) * (arcsineDensity ((a : ℝ) / t) -
        arcsineDensity (((a : ℝ) + 1) / t)) := by
  let g : ℝ → ℝ := fun y => roundingQ ((h : ℝ) * arcsineDensity (y / t))
  have hg : Continuous g :=
    continuous_roundingQ.comp (continuous_const.mul
      (continuous_arcsineDensity.comp (continuous_id.div_const t)))
  have hconst : IntervalIntegrable (fun _y : ℝ => g (a : ℝ))
      MeasureTheory.volume (a : ℝ) ((a : ℝ) + 1) := intervalIntegrable_const
  have hgi : IntervalIntegrable g MeasureTheory.volume (a : ℝ) ((a : ℝ) + 1) :=
    hg.intervalIntegrable _ _
  have hrewrite : g (a : ℝ) - ∫ y in (a : ℝ)..((a : ℝ) + 1), g y =
      ∫ y in (a : ℝ)..((a : ℝ) + 1), (g (a : ℝ) - g y) := by
    rw [intervalIntegral.integral_sub hconst hgi]
    simp
  change |g (a : ℝ) - ∫ y in (a : ℝ)..((a : ℝ) + 1), g y| ≤ _
  rw [hrewrite, ← Real.norm_eq_abs]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (a : ℝ)) (b := (a : ℝ) + 1)
    (C := (h : ℝ) * (arcsineDensity ((a : ℝ) / t) -
      arcsineDensity (((a : ℝ) + 1) / t)))
    (f := fun y => g (a : ℝ) - g y) (by
      intro y hy
      have hy' : y ∈ Set.Ioc (a : ℝ) ((a : ℝ) + 1) := by
        simpa [Set.uIoc_of_le (by linarith : (a : ℝ) ≤ (a : ℝ) + 1)] using hy
      have hp_ay : arcsineDensity (y / t) ≤ arcsineDensity ((a : ℝ) / t) :=
        antitone_arcsineDensity (div_le_div_of_nonneg_right hy'.1.le ht.le)
      have hp_y1 : arcsineDensity (((a : ℝ) + 1) / t) ≤ arcsineDensity (y / t) :=
        antitone_arcsineDensity (div_le_div_of_nonneg_right hy'.2 ht.le)
      have hd : |(h : ℝ) * arcsineDensity ((a : ℝ) / t) -
          (h : ℝ) * arcsineDensity (y / t)| ≤
          (h : ℝ) * (arcsineDensity ((a : ℝ) / t) -
            arcsineDensity (((a : ℝ) + 1) / t)) := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg h),
          abs_of_nonneg (sub_nonneg.mpr hp_ay)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left hp_y1 _) (Nat.cast_nonneg h)
      simpa only [Real.norm_eq_abs, g] using
        (roundingQ_lipschitz ((h : ℝ) * arcsineDensity ((a : ℝ) / t))
          ((h : ℝ) * arcsineDensity (y / t))).trans hd)
  simpa using H

/-- Finite-range Riemann comparison before the change of variables. -/
theorem abs_sum_range_scaledArcsineSample_sub_integral_le
    {t : ℝ} (ht : 0 < t) (h n : ℕ) (L : ℤ) :
    |(∑ r ∈ Finset.range n,
        roundingQ ((h : ℝ) * arcsineDensity (((L + (r : ℤ) : ℤ) : ℝ) / t))) -
      ∫ y in (L : ℝ)..((L : ℝ) + (n : ℝ)),
        roundingQ ((h : ℝ) * arcsineDensity (y / t))| ≤ (h : ℝ) := by
  let p : ℕ → ℝ := fun r => arcsineDensity (((L + (r : ℤ) : ℤ) : ℝ) / t)
  let g : ℝ → ℝ := fun y => roundingQ ((h : ℝ) * arcsineDensity (y / t))
  have hg : Continuous g :=
    continuous_roundingQ.comp (continuous_const.mul
      (continuous_arcsineDensity.comp (continuous_id.div_const t)))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := g) (μ := MeasureTheory.volume)
    (a := fun r : ℕ => (L : ℝ) + (r : ℝ)) (n := n)
    (fun k _ => hg.intervalIntegrable _ _)
  have hcell (r : ℕ) :
      (∫ y in ((L : ℝ) + (r : ℝ))..((L : ℝ) + ((r + 1 : ℕ) : ℝ)), g y) =
        ∫ y in (((L + (r : ℤ) : ℤ) : ℝ))..(((L + (r : ℤ) : ℤ) : ℝ) + 1), g y := by
    push_cast
    congr 1 <;> ring
  have herr (r : ℕ) :
      |g (((L + (r : ℤ) : ℤ) : ℝ)) -
        ∫ y in (((L + (r : ℤ) : ℤ) : ℝ))..(((L + (r : ℤ) : ℤ) : ℝ) + 1), g y| ≤
        (h : ℝ) * (p r - p (r + 1)) := by
    dsimp [g, p]
    convert abs_scaledArcsineSample_sub_cellIntegral_le ht h (L + (r : ℤ)) using 1 <;>
      push_cast <;> ring
  have hInt : (∫ y in (L : ℝ)..((L : ℝ) + (n : ℝ)), g y) =
      ∑ r ∈ Finset.range n,
        ∫ y in (((L + (r : ℤ) : ℤ) : ℝ))..(((L + (r : ℤ) : ℤ) : ℝ) + 1), g y := by
    calc
      _ = ∑ r ∈ Finset.range n,
          ∫ y in ((L : ℝ) + (r : ℝ))..((L : ℝ) + ((r + 1 : ℕ) : ℝ)), g y := by
        simpa using hsum.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        exact hcell r
  have hdiff : (∑ r ∈ Finset.range n, g (((L + (r : ℤ) : ℤ) : ℝ))) -
      ∫ y in (L : ℝ)..((L : ℝ) + (n : ℝ)), g y =
      ∑ r ∈ Finset.range n, (g (((L + (r : ℤ) : ℤ) : ℝ)) -
        ∫ y in (((L + (r : ℤ) : ℤ) : ℝ))..(((L + (r : ℤ) : ℤ) : ℝ) + 1), g y) := by
    rw [hInt, ← Finset.sum_sub_distrib]
  change |(∑ r ∈ Finset.range n, g (((L + (r : ℤ) : ℤ) : ℝ))) -
    ∫ y in (L : ℝ)..((L : ℝ) + (n : ℝ)), g y| ≤ _
  rw [hdiff]
  calc
    _ ≤ ∑ r ∈ Finset.range n,
        |g (((L + (r : ℤ) : ℤ) : ℝ)) -
          ∫ y in (((L + (r : ℤ) : ℤ) : ℝ))..(((L + (r : ℤ) : ℤ) : ℝ) + 1), g y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range n, (h : ℝ) * (p r - p (r + 1)) := by
      exact Finset.sum_le_sum fun r _ => herr r
    _ = (h : ℝ) * (p 0 - p n) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ (h : ℝ) := by
      have hp0 : p 0 ≤ 1 := arcsineDensity_le_one _
      have hpn : 0 ≤ p n := arcsineDensity_nonneg _
      have hh : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
      nlinarith

/-- Outside `[-2,2]`, the profile Riemann integrand vanishes identically. -/
theorem integral_roundingQ_arcsineDensity_eq_profileA_of_le_of_le
    (h : ℕ) {A B : ℝ} (hA : A ≤ -2) (hB : 2 ≤ B) :
    (∫ x in A..B, roundingQ ((h : ℝ) * arcsineDensity x)) = sturmianProfileA h := by
  let g : ℝ → ℝ := fun x => roundingQ ((h : ℝ) * arcsineDensity x)
  have hg : Continuous g := continuous_roundingQ.comp
    (continuous_const.mul continuous_arcsineDensity)
  have hi (a b : ℝ) : IntervalIntegrable g MeasureTheory.volume a b := hg.intervalIntegrable _ _
  have hleft' : (∫ x in A..(-2 : ℝ), g x) = 0 := by
    calc
      _ = ∫ _x in A..(-2 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx' : x ∈ Set.Icc A (-2) := by
          simpa [Set.uIcc_of_le hA] using hx
        exact roundingQ_arcsineDensity_mul_eq_zero_of_le_neg_two h hx'.2
      _ = 0 := by simp
  have hright : (∫ x in (2 : ℝ)..B, g x) = 0 := by
    calc
      _ = ∫ _x in (2 : ℝ)..B, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx' : x ∈ Set.Icc 2 B := by
          simpa [Set.uIcc_of_le hB] using hx
        exact roundingQ_arcsineDensity_mul_eq_zero_of_two_le h hx'.1
      _ = 0 := by simp
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi A (-2)) (hi (-2) 2)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi A 2) (hi 2 B)
  change (∫ x in A..B, g x) = sturmianProfileA h
  unfold sturmianProfileA
  change _ = ∫ x in (-2 : ℝ)..2, g x
  rw [hleft'] at h1
  rw [hright] at h2
  linarith

/-- **Actual arcsine Riemann estimate on a symmetric integer box.**  If the
box covers the arcsine support, the discrete sample sum differs from
`t * A_h` by at most `h`. -/
theorem abs_sum_Ico_scaledArcsineSample_sub_mul_profileA_le
    {t : ℝ} (ht : 0 < t) (h n : ℕ) (hn : 2 * t ≤ (n : ℝ)) :
    |(∑ a ∈ Finset.Ico (-(n : ℤ)) (n : ℤ),
        roundingQ ((h : ℝ) * arcsineDensity ((a : ℝ) / t))) -
      t * sturmianProfileA h| ≤ (h : ℝ) := by
  have hbox : (n : ℤ) = -(n : ℤ) + ((2 * n : ℕ) : ℤ) := by push_cast; ring
  have hIco : Finset.Ico (-(n : ℤ)) (n : ℤ) =
      Finset.Ico (-(n : ℤ)) (-(n : ℤ) + ((2 * n : ℕ) : ℤ)) :=
    congrArg (fun upper : ℤ => Finset.Ico (-(n : ℤ)) upper) hbox
  rw [hIco, sum_Ico_int_eq_sum_range]
  have H := abs_sum_range_scaledArcsineSample_sub_integral_le ht h (2 * n) (-(n : ℤ))
  have hscale : (∫ y in ((-(n : ℤ) : ℤ) : ℝ)..(((-(n : ℤ) : ℤ) : ℝ) + ((2 * n : ℕ) : ℝ)),
      roundingQ ((h : ℝ) * arcsineDensity (y / t))) = t * sturmianProfileA h := by
    rw [intervalIntegral.integral_comp_div
      (fun x => roundingQ ((h : ℝ) * arcsineDensity x)) ht.ne']
    have hlo : (((-(n : ℤ) : ℤ) : ℝ)) / t ≤ -2 := by
      rw [div_le_iff₀ ht]
      push_cast
      linarith
    have hhi : 2 ≤ (((-(n : ℤ) : ℤ) : ℝ) + ((2 * n : ℕ) : ℝ)) / t := by
      rw [le_div_iff₀ ht]
      push_cast
      linarith
    rw [integral_roundingQ_arcsineDensity_eq_profileA_of_le_of_le h hlo hhi]
    simp only [smul_eq_mul]
  rw [hscale] at H
  simpa only [neg_add_cancel_left] using H

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- Scaled arcsine samples vanish outside every integer box containing the
support interval in scaled coordinates. -/
theorem scaledArcsineSample_eq_zero_of_notMem_box {t : ℝ} (ht : 0 < t)
    (h n : ℕ) (hn : 2 * t ≤ (n : ℝ)) {a : ℤ}
    (ha : a ∉ Finset.Ico (-(n : ℤ)) (n : ℤ)) :
    roundingQ ((h : ℝ) * arcsineDensity ((a : ℝ) / t)) = 0 := by
  simp only [Finset.mem_Ico, not_and_or, not_le] at ha
  rcases ha with ha | ha
  · apply roundingQ_arcsineDensity_mul_eq_zero_of_le_neg_two
    rw [div_le_iff₀ ht]
    have ha' : (a : ℝ) < -(n : ℝ) := by exact_mod_cast ha
    push_cast
    linarith
  · apply roundingQ_arcsineDensity_mul_eq_zero_of_two_le
    rw [le_div_iff₀ ht]
    have haZ : (n : ℤ) ≤ a := le_of_not_gt ha
    have ha' : (n : ℝ) ≤ (a : ℝ) := by exact_mod_cast haZ
    exact hn.trans ha'

/-- Full integer-sum form of the actual arcsine Riemann estimate. -/
theorem abs_tsum_scaledArcsineSample_sub_mul_profileA_le
    {t : ℝ} (ht : 0 < t) (h n : ℕ) (hn : 2 * t ≤ (n : ℝ)) :
    |(∑' a : ℤ, roundingQ ((h : ℝ) * arcsineDensity ((a : ℝ) / t))) -
      t * sturmianProfileA h| ≤ (h : ℝ) := by
  classical
  rw [tsum_eq_sum (s := Finset.Ico (-(n : ℤ)) (n : ℤ))
    (fun a ha => scaledArcsineSample_eq_zero_of_notMem_box ht h n hn ha)]
  exact abs_sum_Ico_scaledArcsineSample_sub_mul_profileA_le ht h n hn

/-- The reference-window error vanishes outside a box with enough room for
both the sample support and the length-`h` window on the left. -/
theorem arcsineWindowMean_roundingQ_error_eq_zero_of_notMem_box
    {t : ℝ} (ht : 0 < t) (h n : ℕ)
    (hn : 2 * t ≤ (n : ℝ)) (hCn : ⌈2 * t⌉ + (h : ℤ) + 1 ≤ (n : ℤ))
    {a : ℤ} (ha : a ∉ Finset.Ico (-(n : ℤ)) (n : ℤ)) :
    |roundingQ (arcsineWindowMean t h a) -
      roundingQ ((h : ℝ) * arcsineDensity ((a : ℝ) / t))| = 0 := by
  have hsample := scaledArcsineSample_eq_zero_of_notMem_box ht h n hn ha
  simp only [Finset.mem_Ico, not_and_or, not_le] at ha
  rcases ha with ha | ha
  · have hleft : a + (h : ℤ) ≤ -⌈2 * t⌉ := by omega
    rw [arcsineWindowMean_eq_of_add_le_neg_support ht hleft, hsample]
    simp [roundingQ]
  · have hC : ⌈2 * t⌉ ≤ a := by omega
    rw [arcsineWindowMean_eq_zero_of_support_le ht hC, hsample]
    simp [roundingQ]

/-- Full integer-sum form of the `h²` reference-window comparison, with an
explicit finite radius retained in the statement. -/
theorem tsum_abs_arcsineWindowMean_roundingQ_sub_le_sq_of_radius
    {t : ℝ} (ht : 0 < t) (h n : ℕ)
    (hn : 2 * t ≤ (n : ℝ)) (hCn : ⌈2 * t⌉ + (h : ℤ) + 1 ≤ (n : ℤ))
    (hhn : h ≤ 2 * n) :
    (∑' a : ℤ, |roundingQ (arcsineWindowMean t h a) -
      roundingQ ((h : ℝ) * arcsineDensity ((a : ℝ) / t))|) ≤ (h : ℝ) ^ 2 := by
  classical
  rw [tsum_eq_sum (s := Finset.Ico (-(n : ℤ)) (n : ℤ))
    (fun a ha => arcsineWindowMean_roundingQ_error_eq_zero_of_notMem_box
      ht h n hn hCn ha)]
  exact sum_Ico_abs_arcsineWindowMean_roundingQ_sub_le_sq ht h n hhn

/-- Radius-free full integer-sum reference-window comparison. -/
theorem tsum_abs_arcsineWindowMean_roundingQ_sub_le_sq
    {t : ℝ} (ht : 0 < t) (h : ℕ) :
    (∑' a : ℤ, |roundingQ (arcsineWindowMean t h a) -
      roundingQ ((h : ℝ) * arcsineDensity ((a : ℝ) / t))|) ≤ (h : ℝ) ^ 2 := by
  let C : ℤ := ⌈2 * t⌉
  let n : ℕ := C.toNat + h + 2
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact Int.ceil_nonneg (by positivity)
  have hCn0 : C ≤ (n : ℤ) := by
    dsimp [n]
    rw [Int.toNat_of_nonneg hC0]
    omega
  have hn : 2 * t ≤ (n : ℝ) := by
    calc
      2 * t ≤ (C : ℝ) := Int.le_ceil _
      _ ≤ (n : ℝ) := by exact_mod_cast hCn0
  have hCn : ⌈2 * t⌉ + (h : ℤ) + 1 ≤ (n : ℤ) := by
    dsimp [C] at hCn0 ⊢
    omega
  have hhn : h ≤ 2 * n := by omega
  exact tsum_abs_arcsineWindowMean_roundingQ_sub_le_sq_of_radius
    ht h n hn hCn hhn

/-- Radius-free full integer-sum Riemann comparison for the actual arcsine
coefficients. -/
theorem abs_tsum_scaledArcsineSample_sub_mul_profileA_le'
    {t : ℝ} (ht : 0 < t) (h : ℕ) :
    |(∑' a : ℤ, roundingQ ((h : ℝ) * arcsineDensity ((a : ℝ) / t))) -
      t * sturmianProfileA h| ≤ (h : ℝ) := by
  let C : ℤ := ⌈2 * t⌉
  let n : ℕ := C.toNat + 1
  have hC0 : 0 ≤ C := by
    dsimp [C]
    exact Int.ceil_nonneg (by positivity)
  have hCn0 : C ≤ (n : ℤ) := by
    dsimp [n]
    rw [Int.toNat_of_nonneg hC0]
    omega
  have hn : 2 * t ≤ (n : ℝ) := by
    calc
      2 * t ≤ (C : ℝ) := Int.le_ceil _
      _ ≤ (n : ℝ) := by exact_mod_cast hCn0
  exact abs_tsum_scaledArcsineSample_sub_mul_profileA_le ht h n hn

end LargestTypicalDegrees
