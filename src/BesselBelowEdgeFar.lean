/-
Coarse unweighted and derivative-compatible bounds far below the Bessel edge.

The accepted sharp below-edge theorem assumes `d/t ≤ (π/8)^2`.  Outside
that regime a fixed angle split is enough: the phase is nonstationary on the
two outer intervals and has a uniform second-derivative lower bound on the
two middle intervals.
-/
import BesselBelowEdge

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Explicit constant in the far-below-edge phase estimate. -/
noncomputable def belowEdgeFarPhaseConst : ℝ :=
  4 / (3 * Real.pi ^ 2 / 256) + 36

lemma belowEdgeFarPhaseConst_pos : 0 < belowEdgeFarPhaseConst := by
  unfold belowEdgeFarPhaseConst
  positivity

/-- Fixed-angle oscillatory estimate, uniform throughout the regime not
covered by the sharp small-distance below-edge theorem. -/
theorem norm_integral_besselPhase_below_edge_far
    (n d t : ℝ) (ht : 1 ≤ t) (hn : n = 2 * t - d) (hn0 : 0 ≤ n)
    (hd : t * (Real.pi / 8) ^ 2 ≤ d) :
    ‖∫ θ in 0..Real.pi,
      Complex.exp (((2 * t * Real.sin θ - n * θ : ℝ) : ℂ) * Complex.I)‖ ≤
      belowEdgeFarPhaseConst / Real.sqrt t := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let f : ℝ → ℝ := fun θ => 2 * t * Real.sin θ - n * θ
  let fp : ℝ → ℝ := fun θ => 2 * t * Real.cos θ - n
  let fpp : ℝ → ℝ := fun θ => -(2 * t) * Real.sin θ
  have hf (θ : ℝ) : HasDerivAt f (fp θ) θ := by
    have h := ((Real.hasDerivAt_sin θ).const_mul (2 * t)).sub
      ((hasDerivAt_id θ).const_mul n)
    convert! h using 1
    dsimp [fp]
    ring
  have hfp (θ : ℝ) : HasDerivAt fp (fpp θ) θ := by
    have h := ((Real.hasDerivAt_cos θ).const_mul (2 * t)).sub_const n
    convert! h using 1
    dsimp [fpp]
    ring
  have hfppcont : Continuous fpp := by
    dsimp [fpp]
    fun_prop
  let c₀ : ℝ := 3 * Real.pi ^ 2 / 256
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hleft : ‖∫ θ in 0..Real.pi / 16,
      Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤ 4 / (c₀ * t) := by
    apply norm_integral_cexp_le_of_concave f fp fpp
      (by positivity) (mul_pos hc₀ ht0)
    · intro θ hθ
      exact hf θ
    · intro θ hθ
      exact hfp θ
    · exact hfppcont.continuousOn
    · intro θ hθ
      rw [Set.uIcc_of_le (by positivity : 0 ≤ Real.pi / 16)] at hθ
      have hcos := Real.one_sub_sq_div_two_le_cos (x := θ)
      have hmul := mul_le_mul_of_nonneg_left hcos (show 0 ≤ 2 * t by positivity)
      have hθsq : θ ^ 2 ≤ (Real.pi / 16) ^ 2 := by nlinarith [hθ.1, hθ.2]
      have hθmul := mul_le_mul_of_nonneg_left hθsq ht0.le
      have hnonneg : 0 ≤ fp θ := by
        dsimp [fp]
        rw [hn]
        nlinarith
      rw [abs_of_nonneg hnonneg]
      dsimp [fp]
      rw [hn]
      dsimp [c₀] at hθmul ⊢
      nlinarith
    · intro θ hθ
      rw [Set.uIcc_of_le (by positivity : 0 ≤ Real.pi / 16)] at hθ
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
        (by linarith [hθ.2, Real.pi_pos])
      dsimp [fpp]
      nlinarith
  have hmiddle₁ : ‖∫ θ in Real.pi / 16..Real.pi / 2,
      Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤ 8 / Real.sqrt (t / 4) := by
    apply norm_integral_cexp_le_eight_div_sqrt f fp fpp
      (by linarith [Real.pi_pos]) (by positivity : 0 < t / 4)
    · intro θ hθ
      exact hf θ
    · intro θ hθ
      exact hfp θ
    · exact hfppcont.continuousOn
    · intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 16 ≤ Real.pi / 2)] at hθ
      have hs := Real.mul_le_sin (by linarith [hθ.1, Real.pi_pos] : 0 ≤ θ) hθ.2
      have hs8 : (1 / 8 : ℝ) ≤ Real.sin θ := by
        have hθlow := hθ.1
        have hp := Real.pi_pos
        apply le_trans _ hs
        rw [show (1 / 8 : ℝ) = 2 / Real.pi * (Real.pi / 16) by
          field_simp [Real.pi_ne_zero]; ring]
        gcongr
      have hmul := mul_le_mul_of_nonneg_left hs8 (show 0 ≤ 2 * t by positivity)
      dsimp [fpp]
      nlinarith
  have hmiddle₂ : ‖∫ θ in Real.pi / 2..2 * Real.pi / 3,
      Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤ 8 / Real.sqrt (4 * t / 3) := by
    apply norm_integral_cexp_le_eight_div_sqrt f fp fpp
      (by linarith [Real.pi_pos]) (by positivity : 0 < 4 * t / 3)
    · intro θ hθ
      exact hf θ
    · intro θ hθ
      exact hfp θ
    · exact hfppcont.continuousOn
    · intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ 2 * Real.pi / 3)] at hθ
      have hs := Real.mul_le_sin
        (show 0 ≤ Real.pi - θ by nlinarith [hθ.2, Real.pi_pos])
        (show Real.pi - θ ≤ Real.pi / 2 by nlinarith [hθ.1, Real.pi_pos])
      rw [Real.sin_pi_sub] at hs
      have hs23 : (2 / 3 : ℝ) ≤ Real.sin θ := by
        apply le_trans _ hs
        rw [show (2 / 3 : ℝ) = 2 / Real.pi * (Real.pi / 3) by
          field_simp [Real.pi_ne_zero]]
        gcongr
        linarith [hθ.2]
      have hmul := mul_le_mul_of_nonneg_left hs23 (show 0 ≤ 2 * t by positivity)
      dsimp [fpp]
      nlinarith
  have hright : ‖∫ θ in 2 * Real.pi / 3..Real.pi,
      Complex.exp ((f θ : ℂ) * Complex.I)‖ ≤ 4 / t := by
    apply norm_integral_cexp_le_of_concave f fp fpp
      (by linarith [Real.pi_pos]) ht0
    · intro θ hθ
      exact hf θ
    · intro θ hθ
      exact hfp θ
    · exact hfppcont.continuousOn
    · intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : 2 * Real.pi / 3 ≤ Real.pi)] at hθ
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi
        (show 0 ≤ 2 * Real.pi / 3 by positivity) hθ.2 hθ.1
      have hval : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]
      rw [hval] at hc
      have hnonpos : fp θ ≤ 0 := by
        dsimp [fp]
        nlinarith
      rw [abs_of_nonpos hnonpos]
      dsimp [fp]
      nlinarith
    · intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : 2 * Real.pi / 3 ≤ Real.pi)] at hθ
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [hθ.1, Real.pi_pos]) hθ.2
      dsimp [fpp]
      nlinarith
  let F : ℝ → ℂ := fun θ => Complex.exp ((f θ : ℂ) * Complex.I)
  have hF : Continuous F := by
    dsimp [F, f]
    fun_prop
  have hInt (a b : ℝ) : IntervalIntegrable F volume a b := hF.intervalIntegrable _ _
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hInt 0 (Real.pi / 16)) (hInt (Real.pi / 16) (Real.pi / 2))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hInt 0 (Real.pi / 2)) (hInt (Real.pi / 2) (2 * Real.pi / 3))
  have hs3 := intervalIntegral.integral_add_adjacent_intervals
    (hInt 0 (2 * Real.pi / 3)) (hInt (2 * Real.pi / 3) Real.pi)
  change ‖∫ θ in 0..Real.pi, F θ‖ ≤ _
  rw [← hs3, ← hs2, ← hs1]
  have hraw : ‖((∫ θ in 0..Real.pi / 16, F θ) +
        (∫ θ in Real.pi / 16..Real.pi / 2, F θ)) +
      (∫ θ in Real.pi / 2..2 * Real.pi / 3, F θ) +
      ∫ θ in 2 * Real.pi / 3..Real.pi, F θ‖ ≤
      4 / (c₀ * t) + 8 / Real.sqrt (t / 4) +
        8 / Real.sqrt (4 * t / 3) + 4 / t := by
    calc
      _ ≤ (‖∫ θ in 0..Real.pi / 16, F θ‖ +
          ‖∫ θ in Real.pi / 16..Real.pi / 2, F θ‖) +
          ‖∫ θ in Real.pi / 2..2 * Real.pi / 3, F θ‖ +
          ‖∫ θ in 2 * Real.pi / 3..Real.pi, F θ‖ := by
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ _ := by
        exact add_le_add (add_le_add (add_le_add hleft hmiddle₁) hmiddle₂) hright
  apply hraw.trans
  have hst : Real.sqrt t ≤ t := by
    apply (Real.sqrt_le_left ht0.le).2
    nlinarith
  have hinv : 1 / t ≤ 1 / Real.sqrt t :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr ht0) hst
  have hleft' : 4 / (c₀ * t) ≤ (4 / c₀) / Real.sqrt t := by
    calc
      4 / (c₀ * t) = (4 / c₀) * (1 / t) := by
        field_simp [hc₀.ne', ht0.ne']
      _ ≤ (4 / c₀) * (1 / Real.sqrt t) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (4 / c₀) / Real.sqrt t := by ring
  have hsqrt4 : Real.sqrt (t / 4) = Real.sqrt t / 2 := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
    nlinarith [Real.sq_sqrt ht0.le]
  have hmiddle₁' : 8 / Real.sqrt (t / 4) = 16 / Real.sqrt t := by
    rw [hsqrt4]
    field_simp [(Real.sqrt_pos.mpr ht0).ne']
    <;> norm_num
  have hmiddle₂' : 8 / Real.sqrt (4 * t / 3) ≤ 16 / Real.sqrt t := by
    calc
      8 / Real.sqrt (4 * t / 3) ≤ 8 / Real.sqrt (t / 4) := by
        apply div_le_div_of_nonneg_left (by norm_num)
          (Real.sqrt_pos.mpr (by positivity : 0 < t / 4))
        apply Real.sqrt_le_sqrt
        nlinarith
      _ = 16 / Real.sqrt t := hmiddle₁'
  have hright' : 4 / t ≤ 4 / Real.sqrt t := by
    calc
      4 / t = 4 * (1 / t) := by ring
      _ ≤ 4 * (1 / Real.sqrt t) := by gcongr
      _ = 4 / Real.sqrt t := by ring
  rw [hmiddle₁']
  calc
    4 / (c₀ * t) + 16 / Real.sqrt t + 8 / Real.sqrt (4 * t / 3) + 4 / t ≤
        (4 / c₀) / Real.sqrt t + 16 / Real.sqrt t +
          16 / Real.sqrt t + 4 / Real.sqrt t := by
      exact add_le_add (add_le_add (add_le_add hleft' le_rfl) hmiddle₂') hright'
    _ = (4 / c₀ + 36) / Real.sqrt t := by ring
    _ = belowEdgeFarPhaseConst / Real.sqrt t := by rfl

/-- Fourth-root constant in the far-below-edge Bessel estimate. -/
noncomputable def belowEdgeFarConst : ℝ :=
  2 * belowEdgeFarPhaseConst / Real.pi

/-- Far below the edge, the Bessel value has the paper's `(t*d)^(-1/4)`
scale.  Here `d = 2t-i` and `0 ≤ i`. -/
theorem norm_besselJZ_two_mul_le_below_edge_far (i : ℤ) {t d : ℝ}
    (ht : 1 ≤ t) (hi : (i : ℝ) = 2 * t - d) (hi0 : 0 ≤ (i : ℝ))
    (hd : t * (Real.pi / 8) ^ 2 ≤ d) (hd2 : d ≤ 2 * t) :
    ‖besselJZ i (2 * t)‖ ≤
      belowEdgeFarConst / Real.sqrt (Real.sqrt (t * d)) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hd0 : 0 < d := by
    have hp : 0 < (Real.pi / 8) ^ 2 := by positivity
    exact (mul_pos ht0 hp).trans_le hd
  have hphase := norm_besselJZ_two_mul_le_zero_pi i
    (norm_integral_besselPhase_below_edge_far (i : ℝ) d t ht hi hi0 hd)
  have hbase : ‖besselJZ i (2 * t)‖ ≤
      belowEdgeFarPhaseConst / (Real.pi * Real.sqrt t) := by
    apply hphase.trans_eq
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr ht0).ne']
  have htd : t * d ≤ 2 * t ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hd2 ht0.le
    nlinarith
  have hinner : Real.sqrt (t * d) ≤ 2 * t := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith
  have hq : Real.sqrt (Real.sqrt (t * d)) ≤ 2 * Real.sqrt t := by
    calc
      Real.sqrt (Real.sqrt (t * d)) ≤ Real.sqrt (2 * t) := Real.sqrt_le_sqrt hinner
      _ ≤ 2 * Real.sqrt t := by
        apply (Real.sqrt_le_iff).2
        constructor
        · positivity
        · rw [mul_pow, Real.sq_sqrt ht0.le]
          norm_num
          nlinarith
  have hq0 : 0 < Real.sqrt (Real.sqrt (t * d)) := by
    positivity
  apply hbase.trans
  have hC : 0 ≤ 2 * belowEdgeFarPhaseConst / Real.pi :=
    div_nonneg (mul_nonneg (by norm_num) belowEdgeFarPhaseConst_pos.le) Real.pi_pos.le
  calc
    belowEdgeFarPhaseConst / (Real.pi * Real.sqrt t) =
        (2 * belowEdgeFarPhaseConst / Real.pi) / (2 * Real.sqrt t) := by
      field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr ht0).ne']
      <;> ring
    _ ≤ (2 * belowEdgeFarPhaseConst / Real.pi) /
        Real.sqrt (Real.sqrt (t * d)) :=
      div_le_div_of_nonneg_left hC hq0 hq
    _ = belowEdgeFarConst / Real.sqrt (Real.sqrt (t * d)) := rfl

end LargestTypicalDegrees
