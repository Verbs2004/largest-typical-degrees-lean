import GlobalLagOneResidual

/-!
# Scale limits for central crystallization
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter Asymptotics

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Central sampling radius at a fixed positive multiple of the scale. -/
noncomputable def centralWindowRadius (C : ℝ) (n : ℕ) : ℕ := ⌊C * arcsineScale n⌋₊

/-- The global scale tends to infinity. -/
theorem tendsto_arcsineScale : Tendsto arcsineScale atTop atTop := by
  exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- The reciprocal global scale tends to zero. -/
theorem tendsto_one_div_arcsineScale :
    Tendsto (fun n => (1 : ℝ) / arcsineScale n) atTop (𝓝 0) := by
  have H := tendsto_arcsineScale.inv_tendsto_atTop
  have H' : Tendsto (fun n => (arcsineScale n)⁻¹) atTop (𝓝 0) := H
  simpa only [one_div] using H'

/-- Central sampling radius tends to infinity for `C > 0`. -/
theorem tendsto_centralWindowRadius_atTop {C : ℝ} (hC : 0 < C) :
    Tendsto (centralWindowRadius C) atTop atTop := by
  have hscale : Tendsto (fun n => C * arcsineScale n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hC tendsto_arcsineScale
  exact (tendsto_nat_floor_atTop (α := ℝ)).comp hscale

/-- Central sampling radius has the expected normalized limit. -/
theorem tendsto_centralWindowRadius_div {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n => (centralWindowRadius C n : ℝ) / arcsineScale n)
      atTop (𝓝 C) := by
  have hscale : Tendsto (fun n => C * arcsineScale n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hC tendsto_arcsineScale
  have hratio := (tendsto_nat_floor_div_atTop (R := ℝ)).comp hscale
  have H := (tendsto_const_nhds (x := C)).mul hratio
  have Heq : (fun n => C * ((centralWindowRadius C n : ℝ) /
      (C * arcsineScale n))) =ᶠ[atTop]
      (fun n => (centralWindowRadius C n : ℝ) / arcsineScale n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have ht : 0 < arcsineScale n := by
      apply Real.sqrt_pos.2
      exact_mod_cast (show 0 < n by omega)
    field_simp [ne_of_gt hC, ne_of_gt ht]
  simpa using H.congr' Heq

/-- The arcsine boundary has normalized limit two. -/
theorem tendsto_arcsineBoundary_div :
    Tendsto (fun n => (arcsineBoundary (arcsineScale n) : ℝ) / arcsineScale n)
      atTop (𝓝 2) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hscale : Tendsto (fun n => 2 * arcsineScale n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop htwo tendsto_arcsineScale
  have hratio := (tendsto_nat_ceil_div_atTop (R := ℝ)).comp hscale
  have H := (tendsto_const_nhds (x := (2 : ℝ))).mul hratio
  have Heq : (fun n => 2 * ((arcsineBoundary (arcsineScale n) : ℝ) /
      (2 * arcsineScale n))) =ᶠ[atTop]
      (fun n => (arcsineBoundary (arcsineScale n) : ℝ) / arcsineScale n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have ht : 0 < arcsineScale n := by
      apply Real.sqrt_pos.2
      exact_mod_cast (show 0 < n by omega)
    rw [arcsineBoundary_eq_natCeil]
    field_simp [ne_of_gt htwo, ne_of_gt ht]
  simpa using H.congr' Heq

/-- The arcsine boundary tends to infinity. -/
theorem tendsto_arcsineBoundary_atTop :
    Tendsto (fun n => arcsineBoundary (arcsineScale n)) atTop atTop := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hscale : Tendsto (fun n => 2 * arcsineScale n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop htwo tendsto_arcsineScale
  exact (tendsto_nat_ceil_atTop).comp hscale

/-- Exact support property of the floor sampling radius. -/
theorem abs_div_le_centralWindowRadius {C : ℝ} (hC : 0 ≤ C)
    {n : ℕ} (hn : 0 < n) (a : ℤ)
    (ha : a ∈ Finset.Icc (-(centralWindowRadius C n : ℤ)) (centralWindowRadius C n : ℤ)) :
    |(a : ℝ) / arcsineScale n| ≤ C := by
  have ht : 0 < arcsineScale n := by
    apply Real.sqrt_pos.2
    exact_mod_cast hn
  have haZ : |a| ≤ (centralWindowRadius C n : ℤ) := by
    exact abs_le.mpr ⟨(Finset.mem_Icc.mp ha).1, (Finset.mem_Icc.mp ha).2⟩
  have haR : |(a : ℝ)| ≤ (centralWindowRadius C n : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast haZ
  have hR : (centralWindowRadius C n : ℝ) ≤ C * arcsineScale n := by
    exact Nat.floor_le (mul_nonneg hC (Real.sqrt_nonneg _))
  rw [abs_div, abs_of_pos ht]
  exact (div_le_iff₀ ht).2 (haR.trans hR)

/-- The inverse-radius times any little-o numerator tends to zero. -/
theorem tendsto_inv_two_mul_centralWindowRadius_mul_of_isLittleO
    {C : ℝ} (hC : 0 < C) (B : ℕ → ℝ)
    (hB : B =o[atTop] arcsineScale) :
    Tendsto (fun n => ((2 * (centralWindowRadius C n : ℝ))⁻¹) * B n)
      atTop (𝓝 0) := by
  have hRt := tendsto_centralWindowRadius_div hC
  have hB0 := hB.tendsto_div_nhds_zero
  have hprod := ((hRt.inv₀ (ne_of_gt hC)).const_mul (1 / 2 : ℝ)).mul hB0
  have H : Tendsto (fun n => (1 / 2 : ℝ) *
      ((centralWindowRadius C n : ℝ) / arcsineScale n)⁻¹ * (B n / arcsineScale n))
      atTop (𝓝 0) := by simpa using hprod
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_centralWindowRadius_atTop hC).eventually (eventually_ge_atTop 1)] with n hn hR
  have ht : 0 < arcsineScale n := by
    apply Real.sqrt_pos.2
    exact_mod_cast (show 0 < n by omega)
  have hR0 : 0 < (centralWindowRadius C n : ℝ) := by exact_mod_cast (show 0 < centralWindowRadius C n by omega)
  field_simp [ne_of_gt ht, ne_of_gt hR0]

end LargestTypicalDegrees

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Positive central sampling radius; it agrees with the floor radius at every
positive rank when `C ≥ 2`. -/
noncomputable def centralRadius (C : ℝ) (n : ℕ) : ℕ := max 1 (centralWindowRadius C n)

/-- At positive rank and `C ≥ 2`, the wrapper is exactly the floor radius. -/
theorem centralRadius_eq_centralWindowRadius {C : ℝ} (hC : 2 ≤ C) {n : ℕ} (hn : 1 ≤ n) :
    centralRadius C n = centralWindowRadius C n := by
  have ht : (1 : ℝ) ≤ arcsineScale n := by
    have H := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
    simpa [arcsineScale] using H
  have hreal : (2 : ℝ) ≤ C * arcsineScale n := by nlinarith
  have hfloor : 2 ≤ centralWindowRadius C n := Nat.le_floor hreal
  dsimp [centralRadius]
  omega

/-- The positive central radius is positive at every rank. -/
theorem centralRadius_pos (C : ℝ) (n : ℕ) : 0 < centralRadius C n := by
  dsimp [centralRadius]
  omega

/-- The positive and floor radii agree eventually. -/
theorem eventually_centralRadius_eq {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n in atTop, centralRadius C n = centralWindowRadius C n := by
  have hscale : Tendsto (fun n => C * arcsineScale n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hC tendsto_arcsineScale
  filter_upwards [hscale.eventually (eventually_ge_atTop 2)] with n hn
  have hfloor : 2 ≤ centralWindowRadius C n := Nat.le_floor hn
  dsimp [centralRadius]
  omega

/-- Positive central radius tends to infinity. -/
theorem tendsto_centralRadius_atTop {C : ℝ} (hC : 0 < C) :
    Tendsto (centralRadius C) atTop atTop := by
  apply (tendsto_centralWindowRadius_atTop hC).congr'
  filter_upwards [eventually_centralRadius_eq hC] with n hn
  exact hn.symm

/-- Positive central radius has the same normalized limit. -/
theorem tendsto_centralRadius_div {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n => (centralRadius C n : ℝ) / arcsineScale n) atTop (𝓝 C) := by
  apply (tendsto_centralWindowRadius_div hC).congr'
  filter_upwards [eventually_centralRadius_eq hC] with n hn
  rw [hn]

/-- Exact support for the positive central radius. -/
theorem abs_div_le_centralRadius {C : ℝ} (hC : 2 ≤ C)
    {n : ℕ} (a : ℤ)
    (ha : a ∈ Finset.Icc (-(centralRadius C n : ℤ)) (centralRadius C n : ℤ)) :
    |(a : ℝ) / arcsineScale n| ≤ C := by
  by_cases hn : n = 0
  · subst n
    simp [arcsineScale, show (0 : ℝ) ≤ C by linarith]
  · have hn1 : 1 ≤ n := by omega
    rw [centralRadius_eq_centralWindowRadius hC hn1] at ha
    exact abs_div_le_centralWindowRadius (by linarith) hn1 a ha

/-- Normalized little-o estimate transferred to the positive radius. -/
theorem tendsto_inv_two_mul_centralRadius_mul_of_isLittleO
    {C : ℝ} (hC : 0 < C) (B : ℕ → ℝ)
    (hB : B =o[atTop] arcsineScale) :
    Tendsto (fun n => ((2 * (centralRadius C n : ℝ))⁻¹) * B n) atTop (𝓝 0) := by
  apply (tendsto_inv_two_mul_centralWindowRadius_mul_of_isLittleO hC B hB).congr'
  filter_upwards [eventually_centralRadius_eq hC] with n hn
  rw [hn]

end LargestTypicalDegrees
