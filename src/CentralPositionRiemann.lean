import CentralEmpiricalCounts

/-!
# Riemann convergence of the central lattice-position marginal

The position law is a symmetric lattice empirical measure.  For bounded
Lipschitz test functions we extend by clamping to the observation interval and
estimate every unit lattice cell.  The endpoint hypothesis `R / t → C` is
necessary: an upper support bound alone would also allow a degenerate limit at
zero.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise Real Nat BoundedContinuousFunction

namespace LargestTypicalDegrees

/-- Clamp a real position to the compact observation interval. -/
noncomputable def localClamp (C : ℝ) [Fact (0 < C)] (x : ℝ) : LocalPosition C :=
  Set.projIcc (-C) C (by linarith [Fact.out (p := (0 : ℝ) < C)]) x

/-- Extend a function on the observation interval to all of `ℝ` by clamping. -/
noncomputable def localExtension {C : ℝ} [Fact (0 < C)]
    (f : LocalPosition C → ℝ) : ℝ → ℝ := fun x => f (localClamp C x)

lemma localClamp_centralPosition {C : ℝ} [Fact (0 < C)] (t : ℝ) (a : ℤ) :
    localClamp C ((a : ℝ) / t) = centralPosition C t a := rfl

lemma localClamp_of_mem {C : ℝ} [Fact (0 < C)] {x : ℝ}
    (hx : x ∈ Set.Icc (-C) C) : localClamp C x = ⟨x, hx⟩ := by
  exact Set.projIcc_of_mem (by linarith [Fact.out (p := (0 : ℝ) < C)]) hx

lemma lipschitz_localClamp {C : ℝ} [Fact (0 < C)] :
    LipschitzWith 1 (localClamp C) := by
  exact LipschitzWith.projIcc (by linarith [Fact.out (p := (0 : ℝ) < C)])

lemma lipschitz_localExtension {C : ℝ} [Fact (0 < C)] {L : NNReal}
    (f : LocalPosition C → ℝ) (hf : LipschitzWith L f) :
    LipschitzWith L (localExtension f) := by
  have h := hf.comp (lipschitz_localClamp (C := C))
  change LipschitzWith L (fun x => f (localClamp C x))
  simpa [Function.comp_def] using h

lemma continuous_localExtension {C : ℝ} [Fact (0 < C)] {L : NNReal}
    (f : LocalPosition C → ℝ) (hf : LipschitzWith L f) :
    Continuous (localExtension f) := (lipschitz_localExtension f hf).continuous

@[simp] lemma localExtension_apply_mem {C : ℝ} [Fact (0 < C)]
    (f : LocalPosition C → ℝ) (x : LocalPosition C) :
    localExtension f (x : ℝ) = f x := by
  unfold localExtension localClamp
  rw [Set.projIcc_of_mem _ x.property]

/-- One left-endpoint Riemann cell, after multiplication by the grid scale. -/
lemma abs_lipschitz_sub_scale_intervalIntegral_cell {L : NNReal}
    (F : ℝ → ℝ) (hF : LipschitzWith L F) {t : ℝ} (ht : 0 < t) (a : ℤ) :
    |F ((a : ℝ) / t) -
      t * (∫ x in ((a : ℝ) / t)..(((a : ℝ) + 1) / t), F x)| ≤ (L : ℝ) / t := by
  have hFc : Continuous F := hF.continuous
  have hle : (a : ℝ) / t ≤ ((a : ℝ) + 1) / t :=
    div_le_div_of_nonneg_right (by linarith) ht.le
  have hcell : (((a : ℝ) + 1) / t) - (a : ℝ) / t = 1 / t := by
    field_simp
    ring
  have hInt : (∫ x in ((a : ℝ) / t)..(((a : ℝ) + 1) / t),
        F ((a : ℝ) / t) - F x) =
      (1 / t) * F ((a : ℝ) / t) -
        ∫ x in ((a : ℝ) / t)..(((a : ℝ) + 1) / t), F x := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hFc.intervalIntegrable _ _), intervalIntegral.integral_const, hcell]
    simp [smul_eq_mul]
  have hbound : ‖∫ x in ((a : ℝ) / t)..(((a : ℝ) + 1) / t),
      F ((a : ℝ) / t) - F x‖ ≤
      ((L : ℝ) / t) * |(((a : ℝ) + 1) / t) - (a : ℝ) / t| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hL := hF.norm_sub_le ((a : ℝ) / t) x
    rw [Real.norm_eq_abs]
    calc
      |F ((a : ℝ) / t) - F x| ≤ (L : ℝ) * |(a : ℝ) / t - x| := hL
      _ ≤ (L : ℝ) * (1 / t) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hx' : x ∈ Set.Icc ((a : ℝ) / t) (((a : ℝ) + 1) / t) := by
          rw [Set.uIoc_of_le hle] at hx
          exact ⟨hx.1.le, hx.2⟩
        rw [abs_le]
        constructor <;> linarith [hx'.1, hx'.2]
      _ = (L : ℝ) / t := by ring
  have hEq : F ((a : ℝ) / t) -
      t * (∫ x in ((a : ℝ) / t)..(((a : ℝ) + 1) / t), F x) =
      t * (∫ x in ((a : ℝ) / t)..(((a : ℝ) + 1) / t),
        F ((a : ℝ) / t) - F x) := by
    calc
      _ = t * ((1 / t) * F ((a : ℝ) / t) -
          ∫ x in ((a : ℝ) / t)..(((a : ℝ) + 1) / t), F x) := by
        field_simp
      _ = _ := congrArg (fun z => t * z) hInt.symm
  rw [hEq, abs_mul, abs_of_pos ht]
  calc
    t * ‖∫ x in ((a : ℝ) / t)..(((a : ℝ) + 1) / t),
        F ((a : ℝ) / t) - F x‖ ≤
      t * (((L : ℝ) / t) * |(((a : ℝ) + 1) / t) - (a : ℝ) / t|) :=
        mul_le_mul_of_nonneg_left hbound ht.le
    _ = (L : ℝ) / t := by
      rw [hcell, abs_of_pos (one_div_pos.mpr ht)]
      field_simp

lemma abs_localExtension_sub_scale_intervalIntegral_cell {C : ℝ} [Fact (0 < C)]
    {L : NNReal} (f : LocalPosition C → ℝ) (hf : LipschitzWith L f)
    {t : ℝ} (ht : 0 < t) (a : ℤ) :
    |localExtension f ((a : ℝ) / t) -
      t * (∫ x in ((a : ℝ) / t)..(((a : ℝ) + 1) / t), localExtension f x)| ≤
        (L : ℝ) / t :=
  abs_lipschitz_sub_scale_intervalIntegral_cell (localExtension f)
    (lipschitz_localExtension f hf) ht a

/-- Reindex the symmetric integer sample by `range (2 * R)`. -/
lemma sum_centralSample_eq_sum_range (R : ℕ) (G : ℤ → ℝ) :
    (∑ a ∈ centralSample R, G a) =
      ∑ k ∈ Finset.range (2 * R), G (-(R : ℤ) + (k : ℤ)) := by
  symm
  apply Finset.sum_bij (s := Finset.range (2 * R)) (t := centralSample R)
    (f := fun k => G (-(R : ℤ) + (k : ℤ))) (g := G)
    (fun k _ => -(R : ℤ) + (k : ℤ))
  · intro k hk
    simp only [Finset.mem_range] at hk
    simp only [centralSample, Finset.mem_Ico]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    omega
  · intro a ha
    simp only [centralSample, Finset.mem_Ico] at ha
    refine ⟨(a + (R : ℤ)).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro k hk
    rfl

/-- The entire symmetric-grid Riemann error is at most `L / t`. -/
lemma abs_gridAverage_sub_scale_intervalIntegral {L : NNReal}
    (F : ℝ → ℝ) (hF : LipschitzWith L F) (R : ℕ) (hR : 0 < R)
    {t : ℝ} (ht : 0 < t) :
    |((2 * (R : ℝ))⁻¹) * ∑ k ∈ Finset.range (2 * R),
        F ((-(R : ℤ) + (k : ℤ) : ℤ) / t) -
      (t / (2 * (R : ℝ))) *
        (∫ x in (-(R : ℝ) / t)..((R : ℝ) / t), F x)| ≤ (L : ℝ) / t := by
  let b : ℕ → ℝ := fun k => ((-(R : ℤ) + (k : ℤ) : ℤ) : ℝ) / t
  let D : ℕ → ℝ := fun k => F (b k) - t * (∫ x in b k..b (k + 1), F x)
  have hcell (k : ℕ) : |D k| ≤ (L : ℝ) / t := by
    let a : ℤ := -(R : ℤ) + (k : ℤ)
    have h := abs_lipschitz_sub_scale_intervalIntegral_cell F hF ht a
    have hb : b (k + 1) = (((a : ℝ) + 1) / t) := by
      simp only [b, a, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one]
      push_cast
      ring
    change |F ((a : ℝ) / t) - t * (∫ x in ((a : ℝ) / t)..b (k + 1), F x)| ≤ _
    rw [hb]
    exact h
  have hsumInt : (∑ k ∈ Finset.range (2 * R), ∫ x in b k..b (k + 1), F x) =
      ∫ x in (-(R : ℝ) / t)..((R : ℝ) / t), F x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := F) (a := b) (n := 2 * R) (μ := volume)
      (fun k _ => hF.continuous.intervalIntegrable _ _)
    have hb0 : b 0 = -(R : ℝ) / t := by simp [b]
    have hbN : b (2 * R) = (R : ℝ) / t := by
      simp only [b, Nat.cast_mul, Nat.cast_ofNat]
      push_cast
      ring
    simpa only [hb0, hbN] using h
  have hsumD : (∑ k ∈ Finset.range (2 * R), D k) =
      (∑ k ∈ Finset.range (2 * R), F (b k)) -
        t * (∑ k ∈ Finset.range (2 * R), ∫ x in b k..b (k + 1), F x) := by
    simp only [D, Finset.sum_sub_distrib, Finset.mul_sum]
  have heq : ((2 * (R : ℝ))⁻¹) * ∑ k ∈ Finset.range (2 * R), F (b k) -
      (t / (2 * (R : ℝ))) *
        (∫ x in (-(R : ℝ) / t)..((R : ℝ) / t), F x) =
      ((2 * (R : ℝ))⁻¹) * ∑ k ∈ Finset.range (2 * R), D k := by
    rw [hsumD, hsumInt]
    ring
  change |((2 * (R : ℝ))⁻¹) * ∑ k ∈ Finset.range (2 * R), F (b k) -
    (t / (2 * (R : ℝ))) *
      (∫ x in (-(R : ℝ) / t)..((R : ℝ) / t), F x)| ≤ (L : ℝ) / t
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * (R : ℝ)))]
  calc
    ((2 * (R : ℝ))⁻¹) * |∑ k ∈ Finset.range (2 * R), D k| ≤
      ((2 * (R : ℝ))⁻¹) * ∑ k ∈ Finset.range (2 * R), |D k| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs D (Finset.range (2 * R))
    _ ≤ ((2 * (R : ℝ))⁻¹) * ∑ _k ∈ Finset.range (2 * R), (L : ℝ) / t := by
      gcongr with k hk
      exact hcell k
    _ = (L : ℝ) / t := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul,
        Nat.cast_ofNat]
      field_simp

/-- Integrating the position marginal is the normalized lattice sum. -/
lemma integral_positionLaw_centralEmpiricalLaw {C : ℝ} [Fact (0 < C)]
    (η : ℤ → ℤ) (R : ℕ) (t : ℝ) (hR : 0 < R)
    (f : LocalPosition C → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂(positionLaw (centralEmpiricalLaw C η R t hR) : Measure _)) =
      ((2 * (R : ℝ))⁻¹) * ∑ a ∈ centralSample R, f (centralPosition C t a) := by
  rw [positionLaw_toMeasure]
  change (∫ x, f x ∂Measure.map
    (Prod.fst : LocalPosition C × BinaryConfiguration → LocalPosition C)
    (centralEmpiricalLaw C η R t hR : Measure (LocalPosition C × BinaryConfiguration))) = _
  rw [integral_map_of_stronglyMeasurable measurable_fst hf.stronglyMeasurable]
  exact integral_centralEmpiricalLaw η R t hR
    (hf.comp continuous_fst).stronglyMeasurable

/-- The uniform-law integral as a normalized real interval integral. -/
lemma integral_localUniformMeasure_eq {C : ℝ} [Fact (0 < C)]
    (f : LocalPosition C → ℝ) :
    (∫ x, f x ∂localUniformMeasure C) =
      ((2 * C : ℝ)⁻¹) * ∫ x in Set.Icc (-C) C, localExtension f x := by
  have huniv : (volume (Set.univ : Set (LocalPosition C))) =
      volume (Set.Icc (-C) C) := Measure.Subtype.volume_univ nullMeasurableSet_Icc
  have hsub : (∫ x : LocalPosition C, localExtension f (x : ℝ)
      ∂(Measure.comap Subtype.val (volume : Measure ℝ))) =
      ∫ x in Set.Icc (-C) C, localExtension f x :=
    integral_subtype_comap (α := ℝ) (μ := (volume : Measure ℝ))
      (s := Set.Icc (-C) C) measurableSet_Icc (localExtension f)
  have hleft : (∫ x : LocalPosition C, f x
      ∂(Measure.comap Subtype.val (volume : Measure ℝ))) =
      ∫ x in Set.Icc (-C) C, localExtension f x := by
    rw [← hsub]
    apply integral_congr_ae
    filter_upwards [] with x
    exact (localExtension_apply_mem f x).symm
  rw [localUniformMeasure, integral_smul_measure, huniv, Real.volume_Icc,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal
      (by linarith [Fact.out (p := (0 : ℝ) < C)]), volume_set_coe_def, hleft]
  simp only [smul_eq_mul]
  congr 2
  ring

/-- Continuity of a fixed continuous function's integral over `[-q,q]`. -/
lemma continuous_integral_neg_to (F : ℝ → ℝ) (hF : Continuous F) :
    Continuous (fun q : ℝ => ∫ x in (-q)..q, F x) := by
  let P : ℝ → ℝ := fun q => ∫ x in (0 : ℝ)..q, F x
  have hP : Continuous P :=
    intervalIntegral.continuous_primitive (μ := volume)
      (fun a b => hF.intervalIntegrable a b) 0
  have hEq (q : ℝ) : (∫ x in (-q)..q, F x) = P q - P (-q) := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hF.intervalIntegrable (-q) 0) (hF.intervalIntegrable 0 q)
    rw [intervalIntegral.integral_symm] at h
    change -P (-q) + P q = _ at h
    linarith
  have hc : Continuous (fun q : ℝ => P q - P (-q)) :=
    hP.sub (hP.comp continuous_neg)
  exact hc.congr (fun q => (hEq q).symm)

/-- Riemann convergence of every Lipschitz position observable. -/
lemma tendsto_gridAverage_localExtension {C : ℝ} [Fact (0 < C)] {L : NNReal}
    (f : LocalPosition C → ℝ) (hf : LipschitzWith L f)
    (R : ℕ → ℕ) (t : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0))
    (hRt : Tendsto (fun n => (R n : ℝ) / t n) atTop (𝓝 C)) :
    Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * ∑ a ∈ centralSample (R n),
      f (centralPosition C (t n) a)) atTop (𝓝 (∫ x, f x ∂localUniformMeasure C)) := by
  let F : ℝ → ℝ := localExtension f
  have hF : LipschitzWith L F := lipschitz_localExtension f hf
  have herr : Tendsto (fun n =>
      (((2 * (R n : ℝ))⁻¹) * ∑ a ∈ centralSample (R n),
          f (centralPosition C (t n) a)) -
        (t n / (2 * (R n : ℝ))) *
          (∫ x in (-(R n : ℝ) / t n)..((R n : ℝ) / t n), F x))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => (L : ℝ) / t n)
    · intro n
      rw [Real.norm_eq_abs, sum_centralSample_eq_sum_range]
      exact abs_gridAverage_sub_scale_intervalIntegral F hF (R n) (hR n) (ht n)
    · have h : Tendsto (fun n => (L : ℝ) * (1 / t n)) atTop
          (𝓝 ((L : ℝ) * 0)) := tendsto_const_nhds.mul ht0
      simpa [div_eq_mul_inv, mul_comm] using h
  have hscale : Tendsto (fun n => t n / (2 * (R n : ℝ))) atTop
      (𝓝 (C⁻¹ / 2)) := by
    have hi := hRt.inv₀ (ne_of_gt (Fact.out (p := (0 : ℝ) < C)))
    have hi2 := hi.div_const 2
    apply hi2.congr
    intro n
    have hR0 : (R n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hR n))
    have ht0' : t n ≠ 0 := (ht n).ne'
    field_simp [hR0, ht0']
  have hint : Tendsto (fun n => ∫ x in (-(R n : ℝ) / t n)..((R n : ℝ) / t n), F x)
      atTop (𝓝 (∫ x in (-C)..C, F x)) := by
    have hc := (continuous_integral_neg_to F hF.continuous).tendsto C
    have heq : (fun n => ∫ x in (-(R n : ℝ) / t n)..((R n : ℝ) / t n), F x) =
        (fun q : ℝ => ∫ x in (-q)..q, F x) ∘ (fun n => (R n : ℝ) / t n) := by
      funext n
      simp only [Function.comp_apply, neg_div]
    rw [heq]
    exact hc.comp hRt
  have hprod := hscale.mul hint
  have hmain := herr.add hprod
  rw [integral_localUniformMeasure_eq]
  convert hmain using 1
  · funext n
    ring
  · have hC : (-C : ℝ) ≤ C := by linarith [Fact.out (p := (0 : ℝ) < C)]
    rw [intervalIntegral.integral_of_le hC, ← integral_Icc_eq_integral_Ioc]
    simp only [F]
    ring

/-- **Position marginal.**  With the necessary endpoint hypothesis, the
central empirical position laws converge weakly to normalized Lebesgue measure. -/
theorem tendsto_positionLaw_centralEmpiricalLaw {C : ℝ} [Fact (0 < C)]
    (η : ℕ → ℤ → ℤ) (R : ℕ → ℕ) (t : ℕ → ℝ)
    (hR : ∀ n, 0 < R n) (ht : ∀ n, 0 < t n)
    (ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0))
    (hRt : Tendsto (fun n => (R n : ℝ) / t n) atTop (𝓝 C)) :
    Tendsto (positionLaw ∘ fun n => centralEmpiricalLaw C (η n) (R n) (t n) (hR n))
      atTop (𝓝 (localUniformLaw C)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f _hbounded hfLip
  obtain ⟨L, hf⟩ := hfLip
  have h := tendsto_gridAverage_localExtension f hf R t hR ht ht0 hRt
  apply h.congr
  intro n
  exact (integral_positionLaw_centralEmpiricalLaw (η n) (R n) (t n) (hR n)
    f hf.continuous).symm

end LargestTypicalDegrees
