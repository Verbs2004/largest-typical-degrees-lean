/-
First- and second-derivative oscillatory estimates for Bessel phases.

The fixed-order estimates in `BesselOscillatory` use integration by parts only
away from the zeros of `cos`.  This file treats a general concave phase and
then applies the resulting van der Corput estimate near a stationary point.
-/
import BesselOscillatory

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- First-derivative van der Corput bound for a concave complex phase.  The
constant `4` is two endpoint contributions plus the total variation of
`1 / fp`. -/
theorem norm_integral_cexp_le_of_concave
    (f fp fpp : ℝ → ℝ) {a b m : ℝ}
    (hab : a ≤ b) (hm : 0 < m)
    (hf : ∀ θ ∈ Set.uIcc a b, HasDerivAt f (fp θ) θ)
    (hfp : ∀ θ ∈ Set.uIcc a b, HasDerivAt fp (fpp θ) θ)
    (hfppcont : ContinuousOn fpp (Set.uIcc a b))
    (hmf : ∀ θ ∈ Set.uIcc a b, m ≤ |fp θ|)
    (hconc : ∀ θ ∈ Set.uIcc a b, fpp θ ≤ 0) :
    ‖∫ θ in a..b, Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤ 4 / m := by
  let U : ℝ → ℂ := fun θ => (fp θ : ℂ)⁻¹
  let V : ℝ → ℂ := fun θ => -Complex.I * Complex.exp ((f θ : ℂ) * Complex.I)
  let U' : ℝ → ℂ := fun θ => -(fpp θ : ℂ) / (fp θ : ℂ) ^ 2
  let V' : ℝ → ℂ := fun θ => (fp θ : ℂ) * Complex.exp ((f θ : ℂ) * Complex.I)
  let g : ℝ → ℝ := fun θ => -fpp θ / (fp θ) ^ 2
  have hne (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) : fp θ ≠ 0 := by
    have hpos : 0 < |fp θ| := hm.trans_le (hmf θ hθ)
    exact abs_pos.mp hpos
  have hfcont : ContinuousOn f (Set.uIcc a b) := HasDerivAt.continuousOn hf
  have hfpcont : ContinuousOn fp (Set.uIcc a b) := HasDerivAt.continuousOn hfp
  have hU (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) : HasDerivAt U (U' θ) θ := by
    convert! (hfp θ hθ).ofReal_comp.inv
      (Complex.ofReal_ne_zero.mpr (hne θ hθ)) using 1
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
      U θ * V' θ = Complex.exp ((f θ : ℂ) * Complex.I) := by
    dsimp [U, V']
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hne θ hθ)), one_mul]
  have hUcont : ContinuousOn U (Set.uIcc a b) := by
    apply ContinuousOn.inv₀ (Complex.continuous_ofReal.comp_continuousOn hfpcont)
    intro θ hθ
    exact Complex.ofReal_ne_zero.mpr (hne θ hθ)
  have hVcont : ContinuousOn V (Set.uIcc a b) := by
    exact continuousOn_const.mul
      (((Complex.continuous_ofReal.comp_continuousOn hfcont).mul continuousOn_const).cexp)
  have hU'cont : ContinuousOn U' (Set.uIcc a b) := by
    apply ContinuousOn.div
    · exact (Complex.continuous_ofReal.comp_continuousOn hfppcont).neg
    · exact (Complex.continuous_ofReal.comp_continuousOn hfpcont).pow 2
    · intro θ hθ
      exact pow_ne_zero 2 (by exact_mod_cast hne θ hθ)
  have hV'cont : ContinuousOn V' (Set.uIcc a b) := by
    exact (Complex.continuous_ofReal.comp_continuousOn hfpcont).mul
      (((Complex.continuous_ofReal.comp_continuousOn hfcont).mul continuousOn_const).cexp)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hUcont hVcont
    (fun θ hθ => hU θ (by
      rw [Set.uIcc_of_le hab]
      rw [min_eq_left hab, max_eq_right hab] at hθ
      exact ⟨hθ.1.le, hθ.2.le⟩))
    (fun θ hθ => hV θ (by
      rw [Set.uIcc_of_le hab]
      rw [min_eq_left hab, max_eq_right hab] at hθ
      exact ⟨hθ.1.le, hθ.2.le⟩))
    hU'cont.intervalIntegrable hV'cont.intervalIntegrable
  have hform : (∫ θ in a..b, Complex.exp ((f θ : ℂ) * Complex.I)) =
      U b * V b - U a * V a - ∫ θ in a..b, U' θ * V θ := by
    rw [← hibp]
    apply intervalIntegral.integral_congr
    intro θ hθ
    exact (hprod θ hθ).symm
  have hbound (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) : ‖U θ * V θ‖ ≤ 1 / m := by
    have hm' : m ≤ ‖(fp θ : ℂ)‖ := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hmf θ hθ
    have hpos : 0 < ‖(fp θ : ℂ)‖ := hm.trans_le hm'
    calc
      ‖U θ * V θ‖ = 1 / ‖(fp θ : ℂ)‖ := by
        simp [U, V, Complex.norm_exp_ofReal_mul_I]
      _ ≤ 1 / m := one_div_le_one_div_of_le hm hm'
  have hrem (θ : ℝ) (hθ : θ ∈ Set.uIcc a b) : ‖U' θ * V θ‖ ≤ g θ := by
    have hnn : 0 ≤ -fpp θ := neg_nonneg.mpr (hconc θ hθ)
    have heq : ‖U' θ * V θ‖ = g θ := by
      simp [U', V, g, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, abs_of_nonpos (hconc θ hθ)]
    exact heq.le
  have hgcont : ContinuousOn g (Set.uIcc a b) := by
    apply ContinuousOn.div hfppcont.neg (hfpcont.pow 2)
    intro θ hθ
    exact pow_ne_zero 2 (hne θ hθ)
  have hR : ‖∫ θ in a..b, U' θ * V θ‖ ≤ ∫ θ in a..b, g θ := by
    apply intervalIntegral.norm_integral_le_of_norm_le hab
    · filter_upwards [] with θ hθ
      apply hrem θ
      rw [Set.uIcc_of_le hab]
      exact ⟨hθ.1.le, hθ.2⟩
    · exact hgcont.intervalIntegrable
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
  rw [hform]
  calc
    ‖U b * V b - U a * V a - ∫ θ in a..b, U' θ * V θ‖ ≤
        ‖U b * V b‖ + ‖U a * V a‖ + ‖∫ θ in a..b, U' θ * V θ‖ := by
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ 1 / m + 1 / m + 2 / m := by
      exact add_le_add (add_le_add (hbound b Set.right_mem_uIcc)
        (hbound a Set.left_mem_uIcc)) (hR.trans hgbound)
    _ = 4 / m := by ring

/-- The trivial norm-one estimate for a unimodular oscillatory integrand. -/
lemma norm_integral_cexp_le_length (f : ℝ → ℝ) (a b : ℝ) :
    ‖∫ θ in a..b, Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤ |b - a| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ => Complex.exp ((f θ : ℂ) * Complex.I)) (a := a) (b := b) (C := 1)
    (fun θ hθ => by rw [Complex.norm_exp_ofReal_mul_I])
  simpa using h

/-- Concavity with second derivative at most `-M` gives a linear lower bound
for the first derivative away from a stationary point.  If there is no zero,
the appropriate endpoint can be used instead. -/
lemma abs_deriv_ge_mul_abs_sub_of_concave
    (_f fp fpp : ℝ → ℝ) {a b c M : ℝ}
    (hab : a ≤ b) (hc : c ∈ Set.uIcc a b) (hM : 0 < M)
    (hfp : ∀ θ ∈ Set.uIcc a b, HasDerivAt fp (fpp θ) θ)
    (hMpp : ∀ θ ∈ Set.uIcc a b, M ≤ -fpp θ)
    (hcenter : fp c = 0 ∨ (c = a ∧ fp c ≤ 0) ∨ (c = b ∧ 0 ≤ fp c)) :
    ∀ θ ∈ Set.uIcc a b, M * |θ - c| ≤ |fp θ| := by
  have hcont : ContinuousOn fp (Set.Icc a b) := by
    have h := HasDerivAt.continuousOn hfp
    simpa only [Set.uIcc_of_le hab] using h
  have hsub {x y : ℝ} (hx : x ∈ Set.uIcc a b) (hy : y ∈ Set.uIcc a b)
      (hxy : x ≤ y) : fp y - fp x ≤ -M * (y - x) := by
    have hx' : x ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hx
    have hy' : y ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hy
    apply (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hcont
      (fun z hz => ?_) (fun z hz => ?_) x hx' y hy' hxy
    · have hz' : z ∈ Set.uIcc a b := by
        rw [Set.uIcc_of_le hab]
        exact interior_subset hz
      exact (hfp z hz').differentiableAt.differentiableWithinAt
    · have hz' : z ∈ Set.uIcc a b := by
        rw [Set.uIcc_of_le hab]
        exact interior_subset hz
      rw [(hfp z hz').deriv]
      linarith [hMpp z hz']
  have hc' : c ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hc
  intro θ hθ
  have hθ' : θ ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hθ
  rcases hcenter with hzero | hleft | hright
  · rcases le_total c θ with hle | hle
    · have h := hsub hc hθ hle
      have hd : 0 ≤ θ - c := sub_nonneg.mpr hle
      have hn : fp θ ≤ 0 := by rw [hzero] at h; nlinarith
      rw [abs_of_nonneg hd, abs_of_nonpos hn]
      rw [hzero] at h
      nlinarith
    · have h := hsub hθ hc hle
      have hd : 0 ≤ c - θ := sub_nonneg.mpr hle
      have hn : 0 ≤ fp θ := by rw [hzero] at h; nlinarith
      rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonneg hn]
      rw [hzero] at h
      nlinarith
  · rcases hleft with ⟨rfl, hca⟩
    have hle : c ≤ θ := hθ'.1
    have h := hsub hc hθ hle
    have hd : 0 ≤ θ - c := sub_nonneg.mpr hle
    have hn : fp θ ≤ 0 := by nlinarith
    rw [abs_of_nonneg hd, abs_of_nonpos hn]
    nlinarith
  · rcases hright with ⟨rfl, hcb⟩
    have hle : θ ≤ c := hθ'.2
    have h := hsub hθ hc hle
    have hd : 0 ≤ c - θ := sub_nonneg.mpr hle
    have hn : 0 ≤ fp θ := by nlinarith
    rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonneg hn]
    nlinarith

/-- Second-derivative van der Corput bound with an explicit central
bandwidth.  The center is a stationary point, or an endpoint with the sign
that certifies there is no stationary point in the interval. -/
theorem norm_integral_cexp_le_of_concave_bandwidth
    (f fp fpp : ℝ → ℝ) {a b c M δ : ℝ}
    (hab : a ≤ b) (hc : c ∈ Set.uIcc a b) (hM : 0 < M) (hδ : 0 < δ)
    (hf : ∀ θ ∈ Set.uIcc a b, HasDerivAt f (fp θ) θ)
    (hfp : ∀ θ ∈ Set.uIcc a b, HasDerivAt fp (fpp θ) θ)
    (hfppcont : ContinuousOn fpp (Set.uIcc a b))
    (hMpp : ∀ θ ∈ Set.uIcc a b, M ≤ -fpp θ)
    (hcenter : fp c = 0 ∨ (c = a ∧ fp c ≤ 0) ∨ (c = b ∧ 0 ≤ fp c)) :
    ‖∫ θ in a..b, Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      8 / (M * δ) + 2 * δ := by
  have hc' : c ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using hc
  have hconc : ∀ θ ∈ Set.uIcc a b, fpp θ ≤ 0 := by
    intro θ hθ
    linarith [hMpp θ hθ]
  have hlower := abs_deriv_ge_mul_abs_sub_of_concave f fp fpp hab hc hM hfp hMpp hcenter
  let L : ℝ := max a (c - δ)
  let R : ℝ := min b (c + δ)
  have haL : a ≤ L := le_max_left _ _
  have hLc : L ≤ c := by
    dsimp [L]
    exact max_le hc'.1 (by linarith)
  have hcR : c ≤ R := by
    dsimp [R]
    exact le_min hc'.2 (by linarith)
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
  have hleft : ‖∫ θ in a..L, Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      4 / (M * δ) := by
    by_cases h : a < L
    · have haδ : a < c - δ := by
        by_contra! hn
        have hLa : L = a := max_eq_left hn
        linarith
      have hLeq : L = c - δ := max_eq_right haδ.le
      apply norm_integral_cexp_le_of_concave f fp fpp h.le hMδ
      · intro θ hθ
        exact hf θ (Set.uIcc_subset_uIcc ha_mem hL_mem hθ)
      · intro θ hθ
        exact hfp θ (Set.uIcc_subset_uIcc ha_mem hL_mem hθ)
      · exact hfppcont.mono (Set.uIcc_subset_uIcc ha_mem hL_mem)
      · intro θ hθ
        have hθ' : θ ∈ Set.uIcc a b := Set.uIcc_subset_uIcc ha_mem hL_mem hθ
        have hθL : θ ≤ L := by
          rw [Set.uIcc_of_le h.le] at hθ
          exact hθ.2
        have habs : δ ≤ |θ - c| := by
          rw [abs_of_nonpos (by rw [hLeq] at hθL; linarith)]
          rw [hLeq] at hθL
          linarith
        exact (mul_le_mul_of_nonneg_left habs hM.le).trans (hlower θ hθ')
      · intro θ hθ
        exact hconc θ (Set.uIcc_subset_uIcc ha_mem hL_mem hθ)
    · have hEq : a = L := le_antisymm haL (le_of_not_gt h)
      rw [← hEq]
      simp only [intervalIntegral.integral_same, norm_zero]
      positivity
  have hright : ‖∫ θ in R..b, Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      4 / (M * δ) := by
    by_cases h : R < b
    · have hcδ : c + δ < b := by
        by_contra! hn
        have hRb' : R = b := min_eq_left hn
        linarith
      have hReq : R = c + δ := min_eq_right hcδ.le
      apply norm_integral_cexp_le_of_concave f fp fpp h.le hMδ
      · intro θ hθ
        exact hf θ (Set.uIcc_subset_uIcc hR_mem hb_mem hθ)
      · intro θ hθ
        exact hfp θ (Set.uIcc_subset_uIcc hR_mem hb_mem hθ)
      · exact hfppcont.mono (Set.uIcc_subset_uIcc hR_mem hb_mem)
      · intro θ hθ
        have hθ' : θ ∈ Set.uIcc a b := Set.uIcc_subset_uIcc hR_mem hb_mem hθ
        have hRθ : R ≤ θ := by
          rw [Set.uIcc_of_le h.le] at hθ
          exact hθ.1
        have habs : δ ≤ |θ - c| := by
          rw [abs_of_nonneg (by rw [hReq] at hRθ; linarith)]
          rw [hReq] at hRθ
          linarith
        exact (mul_le_mul_of_nonneg_left habs hM.le).trans (hlower θ hθ')
      · intro θ hθ
        exact hconc θ (Set.uIcc_subset_uIcc hR_mem hb_mem hθ)
    · have hEq : R = b := le_antisymm hRb (le_of_not_gt h)
      rw [hEq]
      simp only [intervalIntegral.integral_same, norm_zero]
      positivity
  have hmiddle : ‖∫ θ in L..R, Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤ 2 * δ := by
    apply (norm_integral_cexp_le_length f L R).trans
    rw [abs_of_nonneg (sub_nonneg.mpr hLR)]
    have hRmax : R ≤ c + δ := min_le_right _ _
    have hLmin : c - δ ≤ L := le_max_right _ _
    linarith
  let F : ℝ → ℂ := fun θ => Complex.exp ((f θ : ℂ) * Complex.I)
  have hfcont : ContinuousOn f (Set.uIcc a b) := HasDerivAt.continuousOn hf
  have hFcont : ContinuousOn F (Set.uIcc a b) := by
    exact (((Complex.continuous_ofReal.comp_continuousOn hfcont).mul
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
    _ ≤ 4 / (M * δ) + 2 * δ + 4 / (M * δ) := by
      exact add_le_add (add_le_add hleft hmiddle) hright
    _ = 8 / (M * δ) + 2 * δ := by ring

/-- A concave phase has either a stationary point or an endpoint with the
appropriate one-sided sign. -/
lemma exists_center_of_concave
    (fp fpp : ℝ → ℝ) {a b M : ℝ} (hab : a ≤ b) (_hM : 0 < M)
    (hfp : ∀ θ ∈ Set.uIcc a b, HasDerivAt fp (fpp θ) θ)
    (_hMpp : ∀ θ ∈ Set.uIcc a b, M ≤ -fpp θ) :
    ∃ c ∈ Set.uIcc a b,
      fp c = 0 ∨ (c = a ∧ fp c ≤ 0) ∨ (c = b ∧ 0 ≤ fp c) := by
  by_cases ha : 0 ≤ fp a
  · by_cases hb : fp b ≤ 0
    · have hcont : ContinuousOn fp (Set.Icc a b) := by
        have h := HasDerivAt.continuousOn hfp
        simpa only [Set.uIcc_of_le hab] using h
      have hz : (0 : ℝ) ∈ Set.Icc (fp b) (fp a) := ⟨hb, ha⟩
      rcases intermediate_value_Icc' hab hcont hz with ⟨c, hc, hfc⟩
      exact ⟨c, by simpa only [Set.uIcc_of_le hab] using hc, Or.inl hfc⟩
    · exact ⟨b, Set.right_mem_uIcc, Or.inr (Or.inr ⟨rfl, le_of_not_ge hb⟩)⟩
  · exact ⟨a, Set.left_mem_uIcc, Or.inr (Or.inl ⟨rfl, le_of_not_ge ha⟩)⟩

/-- Explicit second-derivative van der Corput estimate. -/
theorem norm_integral_cexp_le_eight_div_sqrt
    (f fp fpp : ℝ → ℝ) {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 < M)
    (hf : ∀ θ ∈ Set.uIcc a b, HasDerivAt f (fp θ) θ)
    (hfp : ∀ θ ∈ Set.uIcc a b, HasDerivAt fp (fpp θ) θ)
    (hfppcont : ContinuousOn fpp (Set.uIcc a b))
    (hMpp : ∀ θ ∈ Set.uIcc a b, M ≤ -fpp θ) :
    ‖∫ θ in a..b, Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤
      8 / Real.sqrt M := by
  obtain ⟨c, hc, hcenter⟩ := exists_center_of_concave fp fpp hab hM hfp hMpp
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have h := norm_integral_cexp_le_of_concave_bandwidth f fp fpp hab hc hM
    (show 0 < 2 / Real.sqrt M by positivity) hf hfp hfppcont hMpp hcenter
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
