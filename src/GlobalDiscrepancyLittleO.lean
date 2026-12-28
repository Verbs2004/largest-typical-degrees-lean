import GlobalScaleLimits

/-!
# Little-o cumulative discrepancy for near-maximizer support scales
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter Asymptotics

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Square-root support-logarithm factor appearing in the global height. -/
noncomputable def supportLogRoot (C0 : ℝ) (n : ℕ) : ℝ :=
  √(1 + 8 * Real.log (Real.pi *
    ((2 * globalSupportRadius C0 n + 1 : ℕ) : ℝ))) * √(arcsineScale n)

/-- The support-root factor is dominated by five times the paper error. -/
theorem eventual_supportLogRoot_le_five_paper (C0 : ℝ) :
    ∀ᶠ n : ℕ in atTop, supportLogRoot C0 n ≤ 5 * paperMaxDegreeError n := by
  filter_upwards [eventually_globalSupportAdmissible C0, eventually_ge_atTop 4] with n hs hn
  let t := arcsineScale n
  let N := globalSupportRadius C0 n
  let L := 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))
  let V := t ^ ((2 : ℝ) / 3)
  let P := paperMaxDegreeError n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hnR0 : 0 ≤ (n : ℝ) := by positivity
  have ht : 1 ≤ t := by
    have H := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1)
    simpa [t, arcsineScale] using H
  have ht0 : 0 < t := by linarith
  have hVn : V = (n : ℝ) ^ ((1 : ℝ) / 3) := arcsineScale_two_thirds n
  have hpaper : P = V * Real.log (n : ℝ) := by
    dsimp [P, V]
    rw [paperMaxDegreeError, arcsineScale_two_thirds n]
  have hlogn1 : 1 ≤ Real.log (n : ℝ) := one_le_log_nat_of_four_le hn
  have hlogn0 : 0 ≤ Real.log (n : ℝ) := by linarith
  have hL1 : 1 ≤ L := by
    dsimp [L]
    have hn' : (1 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * N + 1 by omega)
    have harg : 1 ≤ Real.pi * ((2 * N + 1 : ℕ) : ℝ) := by
      nlinarith [Real.pi_gt_three]
    have := Real.log_nonneg harg
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hL25 : L ≤ 25 * Real.log (n : ℝ) := by
    have H := hs.log_le_linear
    change L ≤ 1 + 24 * Real.log (n : ℝ) at H
    nlinarith
  have hLsqrt : √L ≤ 5 * √(Real.log (n : ℝ)) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt hL0, mul_pow, Real.sq_sqrt hlogn0]
    norm_num
    exact hL25
  have hV2 : V ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hVn, ← Real.rpow_natCast, ← Real.rpow_mul hnR0]
    norm_num
  have htV2 : t ≤ V ^ 2 := by
    rw [hV2]
    dsimp [t, arcsineScale]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hsqrtTP : √(t * Real.log (n : ℝ)) ≤ P := by
    rw [hpaper]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
    rw [Real.sq_sqrt (mul_nonneg ht0.le hlogn0), mul_pow]
    calc
      t * Real.log (n : ℝ) ≤ V ^ 2 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right htV2 hlogn0
      _ ≤ V ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
  change √L * √t ≤ 5 * P
  calc
    _ ≤ (5 * √(Real.log (n : ℝ))) * √t :=
      mul_le_mul_of_nonneg_right hLsqrt (Real.sqrt_nonneg _)
    _ = 5 * √(t * Real.log (n : ℝ)) := by
      rw [Real.sqrt_mul ht0.le]
      ring
    _ ≤ 5 * P := mul_le_mul_of_nonneg_left hsqrtTP (by norm_num)

/-- **The actual global height is little-o of the scale.** -/
theorem isLittleO_actualGlobalHeight_of_lowInformation
    (μ : ∀ n : ℕ, YoungDiagramOf n) (C0 Cinfo : ℝ) (hCinfo : 0 < Cinfo)
    (hinfo : ∀ᶠ n in atTop, tableauInformation (μ n).1 ≤ Cinfo * arcsineScale n)
    (hside : ∀ᶠ n in atTop,
      ((μ n).1.rowLen 0 : ℝ) < C0 * arcsineScale n ∧
      ((μ n).1.colLen 0 : ℝ) < C0 * arcsineScale n) :
    (fun n => actualGlobalHeight (μ n).1 (globalSupportRadius C0 n)) =o[atTop]
      arcsineScale := by
  let K := scalarHeightBound (actualBasicConstant Cinfo) 2
  have hK : 0 < K := by
    dsimp [K, scalarHeightBound, scalarEnergyBound, actualBasicConstant]
    have hF := uniformFirstVariationBound_nonneg
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    positivity
  have hupper : ∀ᶠ n in atTop, actualGlobalHeight (μ n).1 (globalSupportRadius C0 n) ≤
      (5 * √K) * paperMaxDegreeError n := by
    filter_upwards [eventually_globalSupportAdmissible C0, eventual_supportLogRoot_le_five_paper C0,
      hinfo, hside, eventually_ge_atTop 4] with n hs hroot hi hside' hn
    let t := arcsineScale n
    let N := globalSupportRadius C0 n
    let L := 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ))
    have hcard : 0 < (μ n).1.card := by rw [(μ n).2]; omega
    have ht : 1 ≤ t := by
      have H := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 1 ≤ n by omega))
      simpa [t, arcsineScale] using H
    have ht' : 1 ≤ arcsineScale (μ n).1.card := by rwa [(μ n).2]
    have hrow : (μ n).1.rowLen 0 ≤ N := side_le_globalSupportRadius_of_lt hside'.1
    have hcol : (μ n).1.colLen 0 ≤ N := side_le_globalSupportRadius_of_lt hside'.2
    have hNc : N ≤ (μ n).1.card := by rw [(μ n).2]; exact hs.card_le
    have hRad : (arcsineRoundedLaw (arcsineScale (μ n).1.card)).radius ≤ N := by
      rw [(μ n).2]
      exact hs.arcsine_le
    have hi' : tableauInformation (μ n).1 ≤ Cinfo * arcsineScale (μ n).1.card := by rwa [(μ n).2]
    have hLt : 1 + 8 * Real.log (Real.pi * ((2 * N + 1 : ℕ) : ℝ)) ≤
        arcsineScale (μ n).1.card := by
      rw [(μ n).2]
      exact hs.log_le_scale
    have H := actual_energy_and_height_bootstrapped (μ n).1 hCinfo hcard ht'
      hrow hcol hRad hNc hi' hLt
    have Hb := H.2.2
    rw [(μ n).2] at Hb
    change actualGlobalHeight (μ n).1 N ≤ √K * √L * √t at Hb
    have hroot' : √L * √t ≤ 5 * paperMaxDegreeError n := hroot
    have hmul := mul_le_mul_of_nonneg_left hroot' (Real.sqrt_nonneg K)
    nlinarith [Hb, hmul]
  have hPaper : paperMaxDegreeError =o[atTop] arcsineScale := by
    change paperMaxDegreeError =o[atTop] (fun n => √(n : ℝ))
    exact isLittleO_paperMaxDegreeError_sqrt
  have hScaled := hPaper.const_mul_left (5 * √K)
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [hScaled.bound hε, hupper] with n he hu
  have hB0 := actualGlobalHeight_nonneg (μ n).1 (globalSupportRadius C0 n)
  have hE0 : 0 ≤ (5 * √K) * paperMaxDegreeError n := hB0.trans hu
  rw [Real.norm_eq_abs, abs_of_nonneg hB0]
  calc
    _ ≤ |(5 * √K) * paperMaxDegreeError n| := by
      rw [abs_of_nonneg hE0]
      exact hu
    _ ≤ ε * ‖arcsineScale n‖ := he

/-- Boundary discrepancy bounds at both arcsine endpoints. -/
theorem eventually_mayaCumulativeDiscrepancy_boundary_le
    (μ : ∀ n : ℕ, YoungDiagramOf n) (C0 Cinfo : ℝ) (hCinfo : 0 < Cinfo)
    (hinfo : ∀ᶠ n in atTop, tableauInformation (μ n).1 ≤ Cinfo * arcsineScale n)
    (hside : ∀ᶠ n in atTop,
      ((μ n).1.rowLen 0 : ℝ) < C0 * arcsineScale n ∧
      ((μ n).1.colLen 0 : ℝ) < C0 * arcsineScale n) :
    ∀ᶠ n in atTop,
      |mayaCumulativeDiscrepancy (μ n).1 (-(arcsineBoundary (arcsineScale n) : ℤ))| ≤
          actualGlobalHeight (μ n).1 (globalSupportRadius C0 n) ∧
      |mayaCumulativeDiscrepancy (μ n).1 (arcsineBoundary (arcsineScale n) : ℤ)| ≤
          actualGlobalHeight (μ n).1 (globalSupportRadius C0 n) := by
  filter_upwards [eventually_globalSupportAdmissible C0, hinfo, hside,
    eventually_ge_atTop 1] with n hs hi hside' hn
  let t := arcsineScale n
  let N := globalSupportRadius C0 n
  have ht0 : 0 < t := by
    apply Real.sqrt_pos.2
    exact_mod_cast (show 0 < n by omega)
  have ht0' : 0 < arcsineScale (μ n).1.card := by rwa [(μ n).2]
  have hrow : (μ n).1.rowLen 0 ≤ N := side_le_globalSupportRadius_of_lt hside'.1
  have hcol : (μ n).1.colLen 0 ≤ N := side_le_globalSupportRadius_of_lt hside'.2
  have hNc : N ≤ (μ n).1.card := by rw [(μ n).2]; exact hs.card_le
  have hRad : (arcsineRoundedLaw (arcsineScale (μ n).1.card)).radius ≤ N := by
    rw [(μ n).2]
    exact hs.arcsine_le
  have hleft := abs_cumulativeDiscrepancy_arcsine_le_globalHeight ht0' (μ n).1
    hrow hcol hRad hNc (-⌈2 * arcsineScale (μ n).1.card⌉)
  have hright := abs_cumulativeDiscrepancy_arcsine_le_globalHeight ht0' (μ n).1
    hrow hcol hRad hNc (⌈2 * arcsineScale (μ n).1.card⌉)
  have hcast : (arcsineBoundary t : ℤ) = ⌈2 * t⌉ := cast_arcsineBoundary ht0
  have hEqL := mayaCumulativeDiscrepancy_eq_arcsine_of_neg_ceil ht0' (μ n).1
    hrow hcol hRad hNc
  have hEqR := mayaCumulativeDiscrepancy_eq_arcsine_of_ceil ht0' (μ n).1
    hrow hcol hRad hNc
  have hcast' : (arcsineBoundary (arcsineScale (μ n).1.card) : ℤ) =
      ⌈2 * arcsineScale (μ n).1.card⌉ := by
    rw [(μ n).2]
    exact hcast
  have hscale : arcsineScale n = arcsineScale (μ n).1.card := by rw [(μ n).2]
  rw [hscale]
  constructor
  · rw [hcast', hEqL]
    simpa only [actualGlobalHeight] using hleft
  · rw [hcast', hEqR]
    simpa only [actualGlobalHeight] using hright

/-- **Lag-one residual-window energy is little-o of the scale.** -/
theorem isLittleO_residualWindowEnergy_one_of_lowInformation
    (μ : ∀ n : ℕ, YoungDiagramOf n) (C0 Cinfo : ℝ) (hCinfo : 0 < Cinfo)
    (hinfo : ∀ᶠ n in atTop, tableauInformation (μ n).1 ≤ Cinfo * arcsineScale n)
    (hside : ∀ᶠ n in atTop,
      ((μ n).1.rowLen 0 : ℝ) < C0 * arcsineScale n ∧
      ((μ n).1.colLen 0 : ℝ) < C0 * arcsineScale n) :
    (fun n => residualWindowEnergy (μ n).1.card 1 (eta (μ n).1)
      (smoothedArcsine (arcsineScale n))) =o[atTop] arcsineScale := by
  have hB := isLittleO_actualGlobalHeight_of_lowInformation μ C0 Cinfo hCinfo hinfo hside
  have hupper : ∀ᶠ n in atTop, residualWindowEnergy (μ n).1.card 1 (eta (μ n).1)
      (smoothedArcsine (arcsineScale n)) ≤
        4 * actualGlobalHeight (μ n).1 (globalSupportRadius C0 n) := by
    filter_upwards [eventually_globalSupportAdmissible C0,
      eventually_mayaCumulativeDiscrepancy_boundary_le μ C0 Cinfo hCinfo hinfo hside,
      eventually_ge_atTop 1] with n hs hd hn
    let t := arcsineScale n
    let N := globalSupportRadius C0 n
    have ht0 : 0 < t := by
      apply Real.sqrt_pos.2
      exact_mod_cast (show 0 < n by omega)
    have hRcard : arcsineBoundary t ≤ (μ n).1.card := by
      rw [(μ n).2]
      exact (arcsineBoundary_le_radius ht0).trans (hs.arcsine_le.trans hs.card_le)
    have hdef := exteriorVacuumDefectCount_le_two_mul (μ n).1 hRcard
      (actualGlobalHeight (μ n).1 N) hd.1 hd.2
    have H := residualWindowEnergy_one_le_two_exterior ht0 (μ n).1
    change residualWindowEnergy (μ n).1.card 1 (eta (μ n).1) (smoothedArcsine t) ≤ _
    change residualWindowEnergy (μ n).1.card 1 (eta (μ n).1) (smoothedArcsine t) ≤
      2 * (exteriorVacuumDefectCount (μ n).1 (arcsineBoundary t) : ℝ) at H
    nlinarith
  have hScaled := hB.const_mul_left 4
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [hScaled.bound hε, hupper] with n he hu
  have hE0 : 0 ≤ residualWindowEnergy (μ n).1.card 1 (eta (μ n).1)
      (smoothedArcsine (arcsineScale n)) := residualWindowEnergy_nonneg _ _ _ _
  have hB0 : 0 ≤ 4 * actualGlobalHeight (μ n).1 (globalSupportRadius C0 n) := by
    have := actualGlobalHeight_nonneg (μ n).1 (globalSupportRadius C0 n)
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hE0]
  calc
    _ ≤ |4 * actualGlobalHeight (μ n).1 (globalSupportRadius C0 n)| := by
      rw [abs_of_nonneg hB0]
      exact hu
    _ ≤ ε * ‖arcsineScale n‖ := he

end LargestTypicalDegrees

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Central-radius cumulative discrepancy bounds for `C > 2`. -/
theorem eventually_mayaCumulativeDiscrepancy_centralRadius_le
    (μ : ∀ n : ℕ, YoungDiagramOf n) {C Cinfo : ℝ} (C0 : ℝ)
    (hC : 2 < C) (hCinfo : 0 < Cinfo)
    (hinfo : ∀ᶠ n in atTop, tableauInformation (μ n).1 ≤ Cinfo * arcsineScale n)
    (hside : ∀ᶠ n in atTop,
      ((μ n).1.rowLen 0 : ℝ) < C0 * arcsineScale n ∧
      ((μ n).1.colLen 0 : ℝ) < C0 * arcsineScale n) :
    ∀ᶠ n in atTop,
      |mayaCumulativeDiscrepancy (μ n).1 (-(centralRadius C n : ℤ))| ≤
          actualGlobalHeight (μ n).1 (globalSupportRadius C0 n) ∧
      |mayaCumulativeDiscrepancy (μ n).1 (centralRadius C n : ℤ)| ≤
          actualGlobalHeight (μ n).1 (globalSupportRadius C0 n) := by
  have hscale : Tendsto (fun n => C * arcsineScale n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by linarith) tendsto_arcsineScale
  filter_upwards [eventually_globalSupportAdmissible C0, hinfo, hside,
    (tendsto_arcsineScale.eventually (eventually_ge_atTop (1 / (C - 2)))),
    (tendsto_centralRadius_atTop (by linarith)).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with n hs hi hside' htLarge hR hn
  let t := arcsineScale n
  let N := globalSupportRadius C0 n
  have ht0 : 0 < t := by
    apply Real.sqrt_pos.2
    exact_mod_cast (show 0 < n by omega)
  have hdiff := (div_le_iff₀ (by linarith : 0 < C - 2)).mp htLarge
  have ht0' : 0 < arcsineScale (μ n).1.card := by rwa [(μ n).2]
  have hbig : 2 * t + 1 ≤ C * t := by
    dsimp [t]
    nlinarith [hdiff]
  have hRreal : 2 * t < (centralRadius C n : ℝ) := by
    have hlo := Nat.sub_one_lt_floor (C * t)
    rw [centralRadius_eq_centralWindowRadius (C := C) (n := n) (by linarith) hn]
    dsimp [centralWindowRadius]
    nlinarith
  have hRceil : ⌈2 * t⌉ ≤ (centralRadius C n : ℤ) := by
    apply Int.ceil_le.mpr
    exact hRreal.le
  have hrow : (μ n).1.rowLen 0 ≤ N := side_le_globalSupportRadius_of_lt hside'.1
  have hcol : (μ n).1.colLen 0 ≤ N := side_le_globalSupportRadius_of_lt hside'.2
  have hNc : N ≤ (μ n).1.card := by rw [(μ n).2]; exact hs.card_le
  have hRad : (arcsineRoundedLaw t).radius ≤ N := hs.arcsine_le
  have hRad' : (arcsineRoundedLaw (arcsineScale (μ n).1.card)).radius ≤ N := by
    rwa [(μ n).2]
  have hEqL := mayaCumulativeDiscrepancy_eq_arcsine_of_reference_vacuum ht0 (μ n).1
    hrow hcol hRad hNc (j := -(centralRadius C n : ℤ))
    (boundedLawPosition_arcsine_eq_vacuum_of_le_neg_ceil ht0 (by omega))
  have hEqR := mayaCumulativeDiscrepancy_eq_arcsine_of_reference_vacuum ht0 (μ n).1
    hrow hcol hRad hNc (j := (centralRadius C n : ℤ))
    (boundedLawPosition_arcsine_eq_vacuum_of_ceil_le ht0 hRceil)
  have hscale : arcsineScale n = arcsineScale (μ n).1.card := by rw [(μ n).2]
  dsimp [t] at hEqL hEqR ⊢
  simp only [N, actualGlobalHeight] at *
  constructor
  · rw [hEqL, hscale]
    exact abs_cumulativeDiscrepancy_arcsine_le_globalHeight ht0' (μ n).1 hrow hcol hRad' hNc
      (-(centralRadius C n : ℤ))
  · rw [hEqR, hscale]
    exact abs_cumulativeDiscrepancy_arcsine_le_globalHeight ht0' (μ n).1 hrow hcol hRad' hNc
      (centralRadius C n : ℤ)

end LargestTypicalDegrees
