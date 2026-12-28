/-
Amplitude-weighted first- and second-derivative oscillatory bounds.

The unweighted versions are in `BesselVanDerCorput`.  Here a smooth real
amplitude is included explicitly, with a supremum and a derivative bound.
-/
import BesselBelowEdge

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- First-derivative van der Corput estimate with a real amplitude. -/
theorem norm_integral_mul_cexp_le_of_concave
    (f fp fpp A A' : ℝ → ℝ) {a b m Amax B : ℝ}
    (hab : a ≤ b) (hm : 0 < m) (hAmax : 0 ≤ Amax) (hB : 0 ≤ B)
    (hf : ∀ θ ∈ Set.uIcc a b, HasDerivAt f (fp θ) θ)
    (hfp : ∀ θ ∈ Set.uIcc a b, HasDerivAt fp (fpp θ) θ)
    (hfppcont : ContinuousOn fpp (Set.uIcc a b))
    (hA : ∀ θ ∈ Set.uIcc a b, HasDerivAt A (A' θ) θ)
    (hA'cont : ContinuousOn A' (Set.uIcc a b))
    (hmf : ∀ θ ∈ Set.uIcc a b, m ≤ |fp θ|)
    (hconc : ∀ θ ∈ Set.uIcc a b, fpp θ ≤ 0)
    (hA0 : ∀ θ ∈ Set.uIcc a b, 0 ≤ A θ)
    (hAb : ∀ θ ∈ Set.uIcc a b, A θ ≤ Amax)
    (hA'b : ∀ θ ∈ Set.uIcc a b, |A' θ| ≤ B) :
    ‖∫ θ in a..b, (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      (4 * Amax + B * (b - a)) / m := by
  let U : ℝ → ℂ := fun θ => (A θ : ℂ) / (fp θ : ℂ)
  let V : ℝ → ℂ := fun θ => -Complex.I * Complex.exp ((f θ : ℂ) * Complex.I)
  let U' : ℝ → ℂ := fun θ =>
    ((A' θ : ℂ) * (fp θ : ℂ) - (A θ : ℂ) * (fpp θ : ℂ)) / (fp θ : ℂ) ^ 2
  let V' : ℝ → ℂ := fun θ => (fp θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)
  let g : ℝ → ℝ := fun θ => -fpp θ / (fp θ) ^ 2
  let R : ℝ → ℝ := fun θ => B / ‖(fp θ : ℂ)‖ + Amax * g θ
  have hne (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) : fp θ ≠ 0 := by
    have hpos : 0 < |fp θ| := hm.trans_le (hmf θ hθ)
    exact abs_pos.mp hpos
  have hfcont : ContinuousOn f (Set.uIcc a b) := HasDerivAt.continuousOn hf
  have hfpcont : ContinuousOn fp (Set.uIcc a b) := HasDerivAt.continuousOn hfp
  have hAcont : ContinuousOn A (Set.uIcc a b) := HasDerivAt.continuousOn hA
  have hU (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) : HasDerivAt U (U' θ) θ := by
    have hd := (hA θ hθ).ofReal_comp.div (hfp θ hθ).ofReal_comp
      (Complex.ofReal_ne_zero.mpr (hne θ hθ))
    convert! hd using 1
  have hV (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) : HasDerivAt V (V' θ) θ := by
    have h := ((hf θ hθ).ofReal_comp.mul_const Complex.I).cexp.const_mul (-Complex.I)
    have heq : -Complex.I *
        (Complex.exp ((f θ : ℂ) * Complex.I) * ((fp θ : ℂ) * Complex.I)) = V' θ := by
      dsimp [V']
      ring_nf
      simp
    rw [heq] at h
    simpa only [V] using h
  have hprod (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) :
      U θ * V' θ = (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I) := by
    dsimp [U, V']
    rw [div_mul_eq_mul_div, ← mul_assoc]
    field_simp [Complex.ofReal_ne_zero.mpr (hne θ hθ)]
  have hUcont : ContinuousOn U (Set.uIcc a b) := by
    apply ContinuousOn.div (Complex.continuous_ofReal.comp_continuousOn hAcont)
      (Complex.continuous_ofReal.comp_continuousOn hfpcont)
    intro θ hθ
    exact Complex.ofReal_ne_zero.mpr (hne θ hθ)
  have hVcont : ContinuousOn V (Set.uIcc a b) := by
    exact continuousOn_const.mul
      (((Complex.continuous_ofReal.comp_continuousOn hfcont).mul continuousOn_const).cexp)
  have hU'cont : ContinuousOn U' (Set.uIcc a b) := by
    apply ContinuousOn.div
    · exact ((Complex.continuous_ofReal.comp_continuousOn hA'cont).mul
        (Complex.continuous_ofReal.comp_continuousOn hfpcont)).sub
        ((Complex.continuous_ofReal.comp_continuousOn hAcont).mul
          (Complex.continuous_ofReal.comp_continuousOn hfppcont))
    · exact (Complex.continuous_ofReal.comp_continuousOn hfpcont).pow 2
    · intro θ hθ
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hne θ hθ))
  have hV'cont : ContinuousOn V' (Set.uIcc a b) := by
    exact (Complex.continuous_ofReal.comp_continuousOn hfpcont).mul
      (((Complex.continuous_ofReal.comp_continuousOn hfcont).mul continuousOn_const).cexp)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hUcont hVcont
    (fun θ hθ => hU θ (by exact ⟨hθ.1.le, hθ.2.le⟩))
    (fun θ hθ => hV θ (by exact ⟨hθ.1.le, hθ.2.le⟩))
    hU'cont.intervalIntegrable hV'cont.intervalIntegrable
  have hform : (∫ θ in a..b, (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)) =
      U b * V b - U a * V a - ∫ θ in a..b, U' θ * V θ := by
    rw [← hibp]
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact (hprod θ hθ).symm
  have hboundary (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) : ‖U θ * V θ‖ ≤ Amax / m := by
    have hm' : m ≤ ‖(fp θ : ℂ)‖ := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hmf θ hθ
    have hpos : 0 < ‖(fp θ : ℂ)‖ := hm.trans_le hm'
    have hAabs : ‖(A θ : ℂ)‖ ≤ Amax := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hA0 θ hθ)]
      exact hAb θ hθ
    calc
      ‖U θ * V θ‖ = ‖(A θ : ℂ)‖ / ‖(fp θ : ℂ)‖ := by
        simp [U, V, norm_div, Complex.norm_exp_ofReal_mul_I]
      _ ≤ Amax / ‖(fp θ : ℂ)‖ := div_le_div_of_nonneg_right hAabs (norm_nonneg _)
      _ ≤ Amax / m := div_le_div_of_nonneg_left hAmax hm hm'
  have hrem (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) : ‖U' θ * V θ‖ ≤ R θ := by
    have hm' : m ≤ ‖(fp θ : ℂ)‖ := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hmf θ hθ
    have hpos : 0 < ‖(fp θ : ℂ)‖ := hm.trans_le hm'
    have hnum : ‖(A' θ : ℂ) * (fp θ : ℂ) - (A θ : ℂ) * (fpp θ : ℂ)‖ ≤
        B * ‖(fp θ : ℂ)‖ + Amax * (-fpp θ) := by
      calc
        ‖(A' θ : ℂ) * (fp θ : ℂ) - (A θ : ℂ) * (fpp θ : ℂ)‖ ≤
            ‖(A' θ : ℂ) * (fp θ : ℂ)‖ + ‖(A θ : ℂ) * (fpp θ : ℂ)‖ := norm_sub_le _ _
        _ = |A' θ| * ‖(fp θ : ℂ)‖ + ‖(A θ : ℂ)‖ * |fpp θ| := by
          simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ B * ‖(fp θ : ℂ)‖ + Amax * (-fpp θ) := by
          have h1 := mul_le_mul_of_nonneg_right (hA'b θ hθ) (norm_nonneg (fp θ : ℂ))
          have h2 : ‖(A θ : ℂ)‖ * |fpp θ| ≤ Amax * (-fpp θ) := by
            rw [abs_of_nonpos (hconc θ hθ), Complex.norm_real,
              Real.norm_of_nonneg (hA0 θ hθ)]
            exact mul_le_mul_of_nonneg_right (hAb θ hθ) (neg_nonneg.mpr (hconc θ hθ))
          exact add_le_add h1 h2
    have hdiv : ‖(A' θ : ℂ) * (fp θ : ℂ) - (A θ : ℂ) * (fpp θ : ℂ)‖ /
        ‖(fp θ : ℂ)‖ ^ 2 ≤ (B * ‖(fp θ : ℂ)‖ + Amax * (-fpp θ)) / ‖(fp θ : ℂ)‖ ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg _)
    calc
      ‖U' θ * V θ‖ = ‖(A' θ : ℂ) * (fp θ : ℂ) - (A θ : ℂ) * (fpp θ : ℂ)‖ /
          ‖(fp θ : ℂ)‖ ^ 2 := by
        simp [U', V, norm_div, Complex.norm_exp_ofReal_mul_I]
      _ ≤ (B * ‖(fp θ : ℂ)‖ + Amax * (-fpp θ)) / ‖(fp θ : ℂ)‖ ^ 2 := hdiv
      _ = R θ := by
        dsimp [R, g]
        field_simp [ne_of_gt hpos, hne θ hθ]
        rw [Complex.norm_real, Real.norm_eq_abs]
        ring_nf
        simp [sq_abs]
        ring
  have hgcont : ContinuousOn g (Set.uIcc a b) := by
    apply ContinuousOn.div hfppcont.neg (hfpcont.pow 2)
    intro θ hθ
    exact pow_ne_zero 2 (hne θ hθ)
  have hRcont : ContinuousOn R (Set.uIcc a b) := by
    apply ContinuousOn.add _ (hgcont.const_mul Amax)
    apply ContinuousOn.div continuousOn_const (Complex.continuous_ofReal.comp_continuousOn hfpcont).norm
    intro θ hθ
    exact norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr (hne θ hθ))
  have hR : ‖∫ θ in a..b, U' θ * V θ‖ ≤ ∫ θ in a..b, R θ := by
    apply intervalIntegral.norm_integral_le_of_norm_le hab
    · filter_upwards [] with θ hθ
      apply hrem θ
      rw [Set.uIcc_of_le hab]
      exact ⟨hθ.1.le, hθ.2⟩
    · exact hRcont.intervalIntegrable
  have hg : (∫ θ in a..b, g θ) = (fp b)⁻¹ - (fp a)⁻¹ := by
    have hreal (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) :
        HasDerivAt (fun y : ℝ => (fp y)⁻¹) (g θ) θ := by
      convert! (hfp θ hθ).inv (hne θ hθ) using 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hreal hgcont.intervalIntegrable
  have hgbound : (∫ θ in a..b, g θ) ≤ 2 / m := by
    rw [hg]
    have ha : |(fp a)⁻¹| ≤ 1 / m := by
      rw [abs_inv]
      simpa [one_div] using one_div_le_one_div_of_le hm (hmf a Set.left_mem_uIcc)
    have hb : |(fp b)⁻¹| ≤ 1 / m := by
      rw [abs_inv]
      simpa [one_div] using one_div_le_one_div_of_le hm (hmf b Set.right_mem_uIcc)
    calc
      (fp b)⁻¹ - (fp a)⁻¹ ≤ |(fp b)⁻¹| + |(fp a)⁻¹| := by
        linarith [le_abs_self ((fp b)⁻¹), neg_abs_le ((fp a)⁻¹)]
      _ ≤ 1 / m + 1 / m := add_le_add hb ha
      _ = 2 / m := by ring
  have hRbound : (∫ θ in a..b, R θ) ≤ B * (b - a) / m + Amax * (2 / m) := by
    let R0 : ℝ → ℝ := fun θ => B / m + Amax * g θ
    have hR0cont : ContinuousOn R0 (Set.uIcc a b) :=
      continuousOn_const.add (hgcont.const_mul Amax)
    have hpoint : ∀ θ ∈ Set.Ioo a b, R θ ≤ R0 θ := by
      intro θ hθ
      have hm' : m ≤ ‖(fp θ : ℂ)‖ := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using hmf θ (by
          rw [Set.uIcc_of_le hab]
          exact ⟨hθ.1.le, hθ.2.le⟩)
      exact add_le_add (div_le_div_of_nonneg_left hB hm hm') le_rfl
    have hconst : (∫ θ in a..b, R0 θ) = B * (b - a) / m +
        Amax * ((fp b)⁻¹ - (fp a)⁻¹) := by
      dsimp [R0]
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (hgcont.const_mul Amax).intervalIntegrable,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hg]
      simp only [smul_eq_mul]
      ring
    calc
      (∫ θ in a..b, R θ) ≤ ∫ θ in a..b, R0 θ := by
        exact intervalIntegral.integral_mono_on_of_le_Ioo hab hRcont.intervalIntegrable
          hR0cont.intervalIntegrable hpoint
      _ = B * (b - a) / m + Amax * ((fp b)⁻¹ - (fp a)⁻¹) := hconst
      _ ≤ B * (b - a) / m + Amax * (2 / m) := by
        have hgbound' : (fp b)⁻¹ - (fp a)⁻¹ ≤ 2 / m := by rwa [← hg]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hgbound' hAmax)
  rw [hform]
  calc
    ‖U b * V b - U a * V a - ∫ θ in a..b, U' θ * V θ‖ ≤
        ‖U b * V b‖ + ‖U a * V a‖ + ‖∫ θ in a..b, U' θ * V θ‖ := by
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ Amax / m + Amax / m + (B * (b - a) / m + Amax * (2 / m)) := by
      exact add_le_add (add_le_add (hboundary b Set.right_mem_uIcc)
        (hboundary a Set.left_mem_uIcc)) (hR.trans hRbound)
    _ = (4 * Amax + B * (b - a)) / m := by ring

/-- A trivial norm bound for an amplitude-weighted unimodular integral. -/
lemma norm_integral_mul_cexp_le_length
    (f A : ℝ → ℝ) (a b Amax : ℝ) (hAmax : 0 ≤ Amax)
    (hf : ContinuousOn f (Set.uIcc a b))
    (hA : ContinuousOn A (Set.uIcc a b))
    (hA0 : ∀ θ ∈ Set.uIcc a b, 0 ≤ A θ)
    (hAb : ∀ θ ∈ Set.uIcc a b, A θ ≤ Amax) :
    ‖∫ θ in a..b, (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      Amax * |b - a| := by
  rcases le_total a b with hab | hba
  · have hmain := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hab
      (f := fun θ => (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I))
      (g := fun _ => Amax) (by
        filter_upwards [] with θ hθ
        have hθ' : θ ∈ Set.uIcc a b := by
          rw [Set.uIcc_of_le hab]
          exact ⟨hθ.1.le, hθ.2⟩
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (hA0 θ hθ')]
        exact hAb θ hθ') intervalIntegrable_const
    calc
      ‖∫ θ in a..b, (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
          ∫ _θ in a..b, Amax := hmain
      _ = Amax * |b - a| := by
        rw [intervalIntegral.integral_const, abs_of_nonneg (sub_nonneg.mpr hab)]
        simp [smul_eq_mul, mul_comm]
  · rw [intervalIntegral.integral_symm]
    have hmain := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hba
      (f := fun θ => (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I))
      (g := fun _ => Amax) (by
        filter_upwards [] with θ hθ
        have hθ' : θ ∈ Set.uIcc a b := by
          rw [Set.uIcc_comm, Set.uIcc_of_le hba]
          exact ⟨hθ.1.le, hθ.2⟩
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (hA0 θ hθ')]
        exact hAb θ hθ') intervalIntegrable_const
    have hnorm : ‖-(∫ θ in b..a, (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I))‖ =
        ‖∫ θ in b..a, (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ := norm_neg _
    rw [hnorm]
    calc
      ‖∫ θ in b..a, (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
          ∫ _θ in b..a, Amax := hmain
      _ = Amax * |b - a| := by
        rw [intervalIntegral.integral_const, abs_of_nonpos (sub_nonpos.mpr hba)]
        simp [smul_eq_mul, mul_comm, abs_sub_comm]

/-- Second-derivative van der Corput estimate with an explicit central band. -/
theorem norm_integral_mul_cexp_le_of_concave_bandwidth
    (f fp fpp A A' : ℝ → ℝ) {a b c M δ Amax B : ℝ}
    (hab : a ≤ b) (hc : c ∈ Set.uIcc a b) (hM : 0 < M) (hδ : 0 < δ)
    (hAmax : 0 ≤ Amax) (hB : 0 ≤ B)
    (hf : ∀ θ ∈ Set.uIcc a b, HasDerivAt f (fp θ) θ)
    (hfp : ∀ θ ∈ Set.uIcc a b, HasDerivAt fp (fpp θ) θ)
    (hfppcont : ContinuousOn fpp (Set.uIcc a b))
    (hA : ∀ θ ∈ Set.uIcc a b, HasDerivAt A (A' θ) θ)
    (hA'cont : ContinuousOn A' (Set.uIcc a b))
    (hMpp : ∀ θ ∈ Set.uIcc a b, M ≤ -fpp θ)
    (hcenter : fp c = 0 ∨ (c = a ∧ fp c ≤ 0) ∨ (c = b ∧ 0 ≤ fp c))
    (hA0 : ∀ θ ∈ Set.uIcc a b, 0 ≤ A θ)
    (hAb : ∀ θ ∈ Set.uIcc a b, A θ ≤ Amax)
    (hA'b : ∀ θ ∈ Set.uIcc a b, |A' θ| ≤ B) :
    ‖∫ θ in a..b, (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      2 * (4 * Amax + B * (b - a)) / (M * δ) + 2 * Amax * δ := by
  have hc' : c ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hc
  have hconc : ∀ θ ∈ Set.uIcc a b, fpp θ ≤ 0 := by
    intro θ hθ
    linarith [hMpp θ hθ]
  have hlower := abs_deriv_ge_mul_abs_sub_of_concave f fp fpp hab hc hM hfp hMpp hcenter
  let L : ℝ := max a (c - δ)
  let R : ℝ := min b (c + δ)
  have haL : a ≤ L := le_max_left _ _
  have hLc : L ≤ c := by dsimp [L]; exact max_le hc'.1 (by linarith)
  have hcR : c ≤ R := by dsimp [R]; exact le_min hc'.2 (by linarith)
  have hRb : R ≤ b := min_le_left _ _
  have hLR : L ≤ R := hLc.trans hcR
  have hLb : L ≤ b := hLc.trans hc'.2
  have haR : a ≤ R := hc'.1.trans hcR
  have ha_mem : a ∈ Set.uIcc a b := Set.left_mem_uIcc
  have hb_mem : b ∈ Set.uIcc a b := Set.right_mem_uIcc
  have hL_mem : L ∈ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact ⟨haL, hLb⟩
  have hR_mem : R ∈ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact ⟨haR, hRb⟩
  have hMδ : 0 < M * δ := mul_pos hM hδ
  have hleft : ‖∫ θ in a..L, (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      (4 * Amax + B * (b - a)) / (M * δ) := by
    by_cases h : a < L
    · have haδ : a < c - δ := by
        by_contra! hn
        have hLa : L = a := max_eq_left hn
        linarith
      have hLeq : L = c - δ := max_eq_right haδ.le
      apply (norm_integral_mul_cexp_le_of_concave f fp fpp A A' h.le hMδ hAmax hB
        (fun θ hθ => hf θ (Set.uIcc_subset_uIcc ha_mem hL_mem hθ))
        (fun θ hθ => hfp θ (Set.uIcc_subset_uIcc ha_mem hL_mem hθ))
        (hfppcont.mono (Set.uIcc_subset_uIcc ha_mem hL_mem))
        (fun θ hθ => hA θ (Set.uIcc_subset_uIcc ha_mem hL_mem hθ))
        (hA'cont.mono (Set.uIcc_subset_uIcc ha_mem hL_mem))
        (fun θ hθ => by
          have hθ' : θ ∈ Set.uIcc a b := Set.uIcc_subset_uIcc ha_mem hL_mem hθ
          have hθL : θ ≤ L := by
            rw [Set.uIcc_of_le h.le] at hθ
            exact hθ.2
          have habs : δ ≤ |θ - c| := by
            rw [abs_of_nonpos (by rw [hLeq] at hθL; linarith)]
            rw [hLeq] at hθL
            linarith
          exact (mul_le_mul_of_nonneg_left habs hM.le).trans (hlower θ hθ'))
        (fun θ hθ => hconc θ (Set.uIcc_subset_uIcc ha_mem hL_mem hθ))
        (fun θ hθ => hA0 θ (Set.uIcc_subset_uIcc ha_mem hL_mem hθ))
        (fun θ hθ => hAb θ (Set.uIcc_subset_uIcc ha_mem hL_mem hθ))
        (fun θ hθ => hA'b θ (Set.uIcc_subset_uIcc ha_mem hL_mem hθ))).trans
      apply div_le_div_of_nonneg_right _ hMδ.le
      have hlength : L - a ≤ b - a := by linarith
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlength hB)
    · have hEq : a = L := le_antisymm haL (le_of_not_gt h)
      rw [← hEq]
      simp only [intervalIntegral.integral_same, norm_zero]
      positivity
  have hright : ‖∫ θ in R..b, (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      (4 * Amax + B * (b - a)) / (M * δ) := by
    by_cases h : R < b
    · have hcδ : c + δ < b := by
        by_contra! hn
        have hRb' : R = b := min_eq_left hn
        linarith
      have hReq : R = c + δ := min_eq_right hcδ.le
      apply (norm_integral_mul_cexp_le_of_concave f fp fpp A A' h.le hMδ hAmax hB
        (fun θ hθ => hf θ (Set.uIcc_subset_uIcc hR_mem hb_mem hθ))
        (fun θ hθ => hfp θ (Set.uIcc_subset_uIcc hR_mem hb_mem hθ))
        (hfppcont.mono (Set.uIcc_subset_uIcc hR_mem hb_mem))
        (fun θ hθ => hA θ (Set.uIcc_subset_uIcc hR_mem hb_mem hθ))
        (hA'cont.mono (Set.uIcc_subset_uIcc hR_mem hb_mem))
        (fun θ hθ => by
          have hθ' : θ ∈ Set.uIcc a b := Set.uIcc_subset_uIcc hR_mem hb_mem hθ
          have hRθ : R ≤ θ := by
            rw [Set.uIcc_of_le h.le] at hθ
            exact hθ.1
          have habs : δ ≤ |θ - c| := by
            rw [abs_of_nonneg (by rw [hReq] at hRθ; linarith)]
            rw [hReq] at hRθ
            linarith
          exact (mul_le_mul_of_nonneg_left habs hM.le).trans (hlower θ hθ'))
        (fun θ hθ => hconc θ (Set.uIcc_subset_uIcc hR_mem hb_mem hθ))
        (fun θ hθ => hA0 θ (Set.uIcc_subset_uIcc hR_mem hb_mem hθ))
        (fun θ hθ => hAb θ (Set.uIcc_subset_uIcc hR_mem hb_mem hθ))
        (fun θ hθ => hA'b θ (Set.uIcc_subset_uIcc hR_mem hb_mem hθ))).trans
      apply div_le_div_of_nonneg_right _ hMδ.le
      have hlength : b - R ≤ b - a := by linarith
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlength hB)
    · have hEq : R = b := le_antisymm hRb (le_of_not_gt h)
      rw [← hEq]
      simp only [intervalIntegral.integral_same, norm_zero]
      positivity
  have hfLR : ContinuousOn f (Set.uIcc L R) :=
    (HasDerivAt.continuousOn hf).mono (Set.uIcc_subset_uIcc hL_mem hR_mem)
  have hALR : ContinuousOn A (Set.uIcc L R) :=
    (HasDerivAt.continuousOn hA).mono (Set.uIcc_subset_uIcc hL_mem hR_mem)
  have hA0LR : ∀ θ ∈ Set.uIcc L R, 0 ≤ A θ := by
    intro θ hθ
    exact hA0 θ (Set.uIcc_subset_uIcc hL_mem hR_mem hθ)
  have hAbLR : ∀ θ ∈ Set.uIcc L R, A θ ≤ Amax := by
    intro θ hθ
    exact hAb θ (Set.uIcc_subset_uIcc hL_mem hR_mem hθ)
  have hmiddle : ‖∫ θ in L..R, (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      2 * Amax * δ := by
    apply (norm_integral_mul_cexp_le_length f A L R Amax hAmax hfLR hALR hA0LR hAbLR).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hLR)]
    have hRmax : R ≤ c + δ := min_le_right _ _
    have hLmin : c - δ ≤ L := le_max_right _ _
    nlinarith
  let F : ℝ → ℂ := fun θ => (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)
  have hFcont : ContinuousOn F (Set.uIcc a b) := by
    exact (Complex.continuous_ofReal.comp_continuousOn (HasDerivAt.continuousOn hA)).mul
      (((Complex.continuous_ofReal.comp_continuousOn (HasDerivAt.continuousOn hf)).mul
        continuousOn_const).cexp)
  have hInt (x y : ℝ) (hx : x ∈ Set.uIcc a b) (hy : y ∈ Set.uIcc a b) :
      IntervalIntegrable F volume x y :=
    (hFcont.mono (Set.uIcc_subset_uIcc hx hy)).intervalIntegrable
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hInt a L ha_mem hL_mem) (hInt L R hL_mem hR_mem)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hInt a R ha_mem hR_mem) (hInt R b hR_mem hb_mem)
  change ‖∫ θ in a..b, F θ‖ ≤ _
  rw [← hs2, ← hs1]
  calc
    ‖(∫ θ in a..L, F θ) + (∫ θ in L..R, F θ) + ∫ θ in R..b, F θ‖ ≤
        ‖∫ θ in a..L, F θ‖ + ‖∫ θ in L..R, F θ‖ + ‖∫ θ in R..b, F θ‖ := by
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (4 * Amax + B * (b - a)) / (M * δ) + 2 * Amax * δ +
        (4 * Amax + B * (b - a)) / (M * δ) := by
      exact add_le_add (add_le_add hleft hmiddle) hright
    _ = 2 * (4 * Amax + B * (b - a)) / (M * δ) + 2 * Amax * δ := by ring

/-- Optimized stationary-band estimate. -/
theorem norm_integral_mul_cexp_le_of_concave_sqrt
    (f fp fpp A A' : ℝ → ℝ) {a b M Amax B : ℝ}
    (hab : a ≤ b) (hM : 0 < M) (hAmax : 0 ≤ Amax) (hB : 0 ≤ B)
    (hf : ∀ θ ∈ Set.uIcc a b, HasDerivAt f (fp θ) θ)
    (hfp : ∀ θ ∈ Set.uIcc a b, HasDerivAt fp (fpp θ) θ)
    (hfppcont : ContinuousOn fpp (Set.uIcc a b))
    (hA : ∀ θ ∈ Set.uIcc a b, HasDerivAt A (A' θ) θ)
    (hA'cont : ContinuousOn A' (Set.uIcc a b))
    (hMpp : ∀ θ ∈ Set.uIcc a b, M ≤ -fpp θ)
    (hA0 : ∀ θ ∈ Set.uIcc a b, 0 ≤ A θ)
    (hAb : ∀ θ ∈ Set.uIcc a b, A θ ≤ Amax)
    (hA'b : ∀ θ ∈ Set.uIcc a b, |A' θ| ≤ B) :
    ‖∫ θ in a..b, (A θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      (8 * Amax + B * (b - a)) / Real.sqrt M := by
  obtain ⟨c, hc, hcenter⟩ := exists_center_of_concave fp fpp hab hM hfp hMpp
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have h := norm_integral_mul_cexp_le_of_concave_bandwidth f fp fpp A A' hab hc hM
    (show 0 < 2 / Real.sqrt M by positivity) hAmax hB hf hfp hfppcont hA hA'cont hMpp
    hcenter hA0 hAb hA'b
  have hden : M * (2 / Real.sqrt M) = 2 * Real.sqrt M := by
    calc
      M * (2 / Real.sqrt M) = (Real.sqrt M) ^ 2 * (2 / Real.sqrt M) := by
        rw [Real.sq_sqrt hM.le]
      _ = 2 * Real.sqrt M := by field_simp [hs.ne']
  rw [hden] at h
  apply h.trans_eq
  field_simp [hs.ne']
  ring

end LargestTypicalDegrees
