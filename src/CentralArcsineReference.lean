import CentralResidualCounts

/-!
# Integrated-arcsine/reference-mean comparison

The reference mean `referenceWindowMean (smoothedArcsine t)` is compared with
`h * arcsineDensity (a / t)`.  Uniform continuity on the compact bulk interval
is sufficient; no global Lipschitz property at the arcsine endpoints is used.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise Real Nat BoundedContinuousFunction

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

/-- A unit-cell average is close to a point value when every integrand is. -/
lemma abs_smoothedArcsine_sub_density_le {t x ε : ℝ} (i : ℤ)
    (h : ∀ y ∈ Set.uIoc (i : ℝ) ((i : ℝ) + 1),
      |arcsineDensity (y / t) - x| ≤ ε) :
    |smoothedArcsine t i - x| ≤ ε := by
  have hc : Continuous (fun y : ℝ => arcsineDensity (y / t)) :=
    continuous_arcsineDensity.comp (continuous_id.div_const t)
  have hInt : (∫ y in (i : ℝ)..((i : ℝ) + 1), arcsineDensity (y / t) - x) =
      smoothedArcsine t i - x := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp [smoothedArcsine]
  rw [← hInt]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (i : ℝ)) (b := (i : ℝ) + 1) (C := ε)
    (f := fun y => arcsineDensity (y / t) - x) (fun y hy => by
      rw [Real.norm_eq_abs]
      exact h y hy)
  rw [Real.norm_eq_abs] at hb
  simpa using hb

/-- A finite window mean is controlled by a uniform bound on its unit cells. -/
lemma abs_referenceWindowMean_sub_le {ρ : ℤ → ℝ} {a : ℤ} {h : ℕ}
    {x ε : ℝ} (hc : ∀ i ∈ Finset.Ico a (a + (h : ℤ)), |ρ i - x| ≤ ε) :
    |referenceWindowMean ρ a h - (h : ℝ) * x| ≤ (h : ℝ) * ε := by
  calc
    |referenceWindowMean ρ a h - (h : ℝ) * x| =
        |∑ i ∈ Finset.Ico a (a + (h : ℤ)), (ρ i - x)| := by
      congr 1
      rw [Finset.sum_sub_distrib]
      simp [referenceWindowMean, intervalSum]
    _ ≤ ∑ i ∈ Finset.Ico a (a + (h : ℤ)), |ρ i - x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.Ico a (a + (h : ℤ)), ε := by
      apply Finset.sum_le_sum
      intro i hi
      exact hc i hi
    _ = (h : ℝ) * ε := by simp

/-- Uniform continuity of the arcsine density on the compact bulk. -/
lemma uniformContinuousOn_arcsineDensity_Icc :
    UniformContinuousOn arcsineDensity (Set.Icc (-2) 2) :=
  isCompact_Icc.uniformContinuousOn_of_continuous continuous_arcsineDensity.continuousOn

/-- Eventually, every point of every fixed shifted length-`h` window is
arbitrarily close in profile value to the value at the window's central site. -/
lemma eventually_arcsineDensity_window_close
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0))
    (r : ℤ) (h : ℕ) (κ : ℝ) (hκ : 0 < κ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : ℤ, |(a : ℝ) / t n| < 2 - κ →
      ∀ i ∈ Finset.Ico (a + r) (a + r + (h : ℤ)),
      ∀ y ∈ Set.uIoc (i : ℝ) ((i : ℝ) + 1),
        dist (arcsineDensity (y / t n)) (arcsineDensity ((a : ℝ) / t n)) < ε := by
  obtain ⟨ζ, hζ, hUC⟩ := Metric.uniformContinuousOn_iff.mp
    uniformContinuousOn_arcsineDensity_Icc ε hε
  let B : ℝ := |(r : ℝ)| + (h : ℝ) + 1
  let η : ℝ := min ζ (κ / 2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hη : 0 < η := lt_min hζ (by linarith)
  have hBt : Tendsto (fun n => B / t n) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => B * (1 / t n)) atTop (𝓝 (B * 0)) :=
      tendsto_const_nhds.mul ht0
    simpa [div_eq_mul_inv] using hh
  filter_upwards [hBt.eventually_lt_const hη] with n hn
  intro a ha i hi y hy
  have hia := Finset.mem_Ico.mp hi
  have hy' : y ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1) := by
    rw [Set.uIoc_of_le (by linarith : (i : ℝ) ≤ (i : ℝ) + 1)] at hy
    exact ⟨hy.1.le, hy.2⟩
  have hy_a : |(y - (a : ℝ)) / t n| ≤ B / t n := by
    rw [abs_div, abs_of_pos (ht n)]
    apply (div_le_div_of_nonneg_right _ (ht n).le)
    rw [abs_le]
    have hrabs : -( |(r : ℝ)| ) ≤ (r : ℝ) := neg_abs_le (r : ℝ)
    have hrabs' : (r : ℝ) ≤ |(r : ℝ)| := le_abs_self (r : ℝ)
    have hia1 : (a : ℝ) + (r : ℝ) ≤ (i : ℝ) := by exact_mod_cast hia.1
    have hia2 : (i : ℝ) < (a : ℝ) + (r : ℝ) + (h : ℝ) := by exact_mod_cast hia.2
    constructor <;> dsimp [B] <;> linarith [hy'.1, hy'.2]
  have hclose : dist (y / t n) ((a : ℝ) / t n) < ζ := by
    rw [Real.dist_eq, div_sub_div_same]
    exact hy_a.trans_lt (hn.trans_le (min_le_left _ _))
  have hxIcc : (a : ℝ) / t n ∈ Set.Icc (-2 : ℝ) 2 := by
    have hx : |(a : ℝ) / t n| ≤ 2 := by
      have ha' := abs_lt.mp ha
      rw [abs_le]
      constructor <;> linarith
    exact abs_le.mp hx
  have hmargin : dist (y / t n) ((a : ℝ) / t n) < κ / 2 := by
    rw [Real.dist_eq, div_sub_div_same]
    exact hy_a.trans_lt (hn.trans_le (min_le_right _ _))
  have hyIcc : y / t n ∈ Set.Icc (-2 : ℝ) 2 := by
    have hyabs : |y / t n| < 2 := by
      have htri : |y / t n| ≤ |(a : ℝ) / t n| +
          |y / t n - (a : ℝ) / t n| := by
        calc
          |y / t n| = |(a : ℝ) / t n + (y / t n - (a : ℝ) / t n)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have ha' := abs_lt.mp ha
      rw [Real.dist_eq] at hmargin
      have hx : |(a : ℝ) / t n| < 2 - κ := ha
      linarith
    exact ⟨by linarith [neg_abs_le (y / t n)], by linarith [le_abs_self (y / t n)]⟩
  have h := hUC (y / t n) hyIcc ((a : ℝ) / t n) hxIcc hclose
  exact h

/-- The actual integrated reference mean approaches the pointwise arcsine
mean, uniformly on every fixed rational bulk margin. -/
lemma eventually_abs_referenceWindowMean_arcsineDensity_sub
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0))
    (r : ℤ) (h : ℕ) (κ : ℝ) (hκ : 0 < κ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ a : ℤ, |(a : ℝ) / t n| < 2 - κ →
      |referenceWindowMean (smoothedArcsine (t n)) (a + r) h -
        (h : ℝ) * arcsineDensity ((a : ℝ) / t n)| < δ := by
  let ε : ℝ := δ / ((h : ℝ) + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  filter_upwards [eventually_arcsineDensity_window_close t ht ht0 r h κ hκ ε hε]
    with n hn
  intro a ha
  have hc : ∀ i ∈ Finset.Ico (a + r) (a + r + (h : ℤ)),
      |smoothedArcsine (t n) i - arcsineDensity ((a : ℝ) / t n)| ≤ ε := by
    intro i hi
    apply abs_smoothedArcsine_sub_density_le
    intro y hy
    have hclose := hn a ha i hi y hy
    rw [Real.dist_eq] at hclose
    exact hclose.le
  have hb := abs_referenceWindowMean_sub_le hc
  apply hb.trans_lt
  have hh : (h : ℝ) < (h : ℝ) + 1 := by linarith
  dsimp [ε]
  have hden : 0 < (h : ℝ) + 1 := by positivity
  calc
    (h : ℝ) * (δ / ((h : ℝ) + 1)) = ((h : ℝ) / ((h : ℝ) + 1)) * δ := by ring
    _ < 1 * δ := by
      apply mul_lt_mul_of_pos_right _ hδ
      exact (div_lt_one hden).mpr hh
    _ = δ := one_mul δ

/-- Eventually the integrated reference mean and the pointwise arcsine mean
have the same adjacent integers at every site satisfying the open bad-window
margin. -/
lemma eventually_floor_ceil_referenceWindowMean_arcsineDensity
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0))
    (r : ℤ) (h : ℕ) (κ δ : ℝ) (hκ : 0 < κ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ a : ℤ, |(a : ℝ) / t n| < 2 - κ →
      δ < integerDist ((h : ℝ) * arcsineDensity ((a : ℝ) / t n)) →
      ⌊referenceWindowMean (smoothedArcsine (t n)) (a + r) h⌋ =
        ⌊(h : ℝ) * arcsineDensity ((a : ℝ) / t n)⌋ ∧
      ⌈referenceWindowMean (smoothedArcsine (t n)) (a + r) h⌉ =
        ⌈(h : ℝ) * arcsineDensity ((a : ℝ) / t n)⌉ := by
  filter_upwards [eventually_abs_referenceWindowMean_arcsineDensity_sub
    t ht ht0 r h κ hκ δ hδ] with n hn
  intro a ha hdist
  exact floor_ceil_eq_of_integerDist hδ hdist (hn a ha)

/-- Dropping no nonnegative term bounds the shifted central residual by the
standard residual energy on any enclosing start box. -/
lemma centralResidualEnergy_le_residualWindowEnergy
    (R N : ℕ) (r : ℤ) (h : ℕ) (η : ℤ → ℤ) (ρ : ℤ → ℝ)
    (hsub : ∀ a ∈ centralSample R, a + r ∈ startBox N h) :
    centralResidualEnergy R r h η ρ ≤ residualWindowEnergy N h η ρ := by
  let f : ℤ → ℝ := fun b => roundingResidual (integerWindowCount η b h)
    (referenceWindowMean ρ b h)
  let S : Finset ℤ := (centralSample R).image (fun a => a + r)
  have hS : S ⊆ startBox N h := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact hsub a ha
  have hinj : Set.InjOn (fun a : ℤ => a + r) (centralSample R) :=
    (add_left_injective r).injOn
  change (∑ a ∈ centralSample R, f (a + r)) ≤ ∑ b ∈ startBox N h, f b
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hS
    (fun b _ _ => roundingResidual_nonneg _ _)

/-- A standard start-box residual-energy estimate supplies the shifted central
residual estimate, once the shifted sample is contained in that box. -/
lemma tendsto_centralResidualFraction_of_windowEnergy
    (R N : ℕ → ℕ) (r : ℤ) (h : ℕ) (η : ℕ → ℤ → ℤ) (ρ : ℕ → ℤ → ℝ)
    (hsub : ∀ᶠ n in atTop, ∀ a ∈ centralSample (R n), a + r ∈ startBox (N n) h)
    (henergy : Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) *
      residualWindowEnergy (N n) h (η n) (ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) *
      centralResidualEnergy (R n) r h (η n) (ρ n)) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [] with n
    exact mul_nonneg (by positivity) (centralResidualEnergy_nonneg _ _ _ _ _)
  · filter_upwards [hsub] with n hn
    exact mul_le_mul_of_nonneg_left
      (centralResidualEnergy_le_residualWindowEnergy (R n) (N n) r h (η n) (ρ n) hn)
      (by positivity : 0 ≤ ((2 * (R n : ℝ))⁻¹))
  · exact henergy

/-- **Two-value bad-fraction estimate.**  The actual smoothed-arcsine
reference comparison is proved; the fixed-lag residual-energy bound remains an
explicit input. -/
theorem tendsto_centralBadWindowFraction_arcsine_of_residual
    (R : ℕ → ℕ) (hR : ∀ n, 0 < R n)
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0))
    (η : ℕ → ℤ → ℤ) (r : ℤ) (h : ℕ) (κ δ : ℝ) (hκ : 0 < κ) (hδ : 0 < δ)
    (henergy : Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) *
      centralResidualEnergy (R n) r h (η n) (smoothedArcsine (t n))) atTop (𝓝 0)) :
    Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * ∑ a ∈ centralSample (R n),
      if |(a : ℝ) / t n| < 2 - κ ∧
        δ < integerDist ((h : ℝ) * arcsineDensity ((a : ℝ) / t n)) ∧
        translateConfiguration a (η n) ∉
          twoValueEvent (arcsineDensity ((a : ℝ) / t n)) r h
      then (1 : ℝ) else 0) atTop (𝓝 0) := by
  apply tendsto_centralBadWindowFraction_of_residual R hR t η
    (fun n => smoothedArcsine (t n)) r h κ δ hδ henergy
  filter_upwards [eventually_floor_ceil_referenceWindowMean_arcsineDensity
    t ht ht0 r h κ δ hκ hδ] with n hn
  intro a ha hmargin hdist
  exact hn a hmargin hdist

end LargestTypicalDegrees
