/-
Laurent circle integrals and exponential tilting bounds for the actual
integer-order Bessel functions defined in `BesselJ`.
-/
import BesselFourier

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- The Laurent coefficient of the Jacobi--Anger generating function on an
arbitrary positively oriented circle centered at zero. -/
theorem circleIntegral_besselCoefficient (n : ℤ) (x R : ℝ) (hR : 0 < R) :
    (∮ w in C(0, R), Complex.exp ((x : ℂ) / 2 * (w - w⁻¹)) * w ^ (-n - 1)) =
      (2 * (Real.pi : ℂ) * Complex.I) * (besselJZ n x : ℂ) := by
  let F : ℤ → ℝ → ℂ := fun z θ =>
    deriv (circleMap 0 R) θ •
      ((besselJZ z x : ℂ) * (circleMap 0 R θ) ^ (z - n - 1))
  let f : ℝ → ℂ := fun θ =>
    deriv (circleMap 0 R) θ •
      (Complex.exp ((x : ℂ) / 2 * (circleMap 0 R θ - (circleMap 0 R θ)⁻¹)) *
        (circleMap 0 R θ) ^ (-n - 1))
  have hsum (θ : ℝ) : HasSum (fun z => F z θ) (f θ) := by
    have hw : circleMap (0 : ℂ) R θ ≠ 0 := circleMap_ne_center hR.ne'
    have h := (hasSum_besselJZ_complex_zpow x (circleMap 0 R θ) hw).mul_right
      ((circleMap 0 R θ) ^ (-n - 1))
    have h' := h.const_smul (deriv (circleMap 0 R) θ)
    apply h'.congr_fun
    intro z
    dsimp only [F, f]
    rw [show z - n - 1 = z + (-n - 1) by ring, zpow_add₀ hw]
    ring
  let bound : ℤ → ℝ → ℝ := fun z _ =>
    R * ‖(besselJZ z x : ℂ) * (R : ℂ) ^ z‖ * ‖(R : ℂ) ^ (-n - 1)‖
  have hinterchange : HasSum
      (fun z => ∮ w in C(0, R), (besselJZ z x : ℂ) * w ^ (z - n - 1))
      (∮ w in C(0, R), Complex.exp ((x : ℂ) / 2 * (w - w⁻¹)) * w ^ (-n - 1)) := by
    have hi := intervalIntegral.hasSum_integral_of_dominated_convergence
      (a := 0) (b := 2 * Real.pi) (F := F) (f := f) (μ := volume) bound
      (by
        intro z
        apply Continuous.aestronglyMeasurable
        have hc : Continuous (circleMap (0 : ℂ) R) := continuous_circleMap _ _
        have hz : Continuous (fun θ => (circleMap (0 : ℂ) R θ) ^ (z - n - 1)) :=
          hc.zpow₀ _ (fun θ => Or.inl (circleMap_ne_center hR.ne'))
        have hd : Continuous (deriv (circleMap (0 : ℂ) R)) :=
          (contDiff_circleMap (0 : ℂ) R (n := 1)).continuous_deriv le_rfl
        exact (hd.smul (continuous_const.mul hz)))
      (by
        intro z
        filter_upwards [] with θ hθ
        have hw : circleMap (0 : ℂ) R θ ≠ 0 := circleMap_ne_center hR.ne'
        dsimp only [F, bound]
        rw [show z - n - 1 = z + (-n - 1) by ring, zpow_add₀ hw]
        simp only [norm_smul, norm_mul, deriv_circleMap, norm_circleMap_zero,
          Complex.norm_I, mul_one, norm_zpow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hR]
        ring_nf
        exact le_rfl)
      (by
        filter_upwards [] with θ hθ
        have hs := (summable_besselJZ_complex_zpow x (R : ℂ)
          (by exact_mod_cast hR.ne')).norm
        exact (((hs.mul_left R).mul_right ‖(R : ℂ) ^ (-n - 1)‖).congr
          (fun z => by dsimp only [bound])))
      (by
        have heq : (fun _ : ℝ => ∑' z, bound z 0) =
            (fun _ : ℝ => ∑' z, bound z (2 * Real.pi)) := rfl
        rw [heq]
        exact intervalIntegrable_const)
      (by filter_upwards [] with θ hθ; exact hsum θ)
    simpa only [circleIntegral, F, f] using hi
  have hsingle :
      (fun z => ∮ w in C(0, R), (besselJZ z x : ℂ) * w ^ (z - n - 1)) =
        (fun z => if z = n then (2 * (Real.pi : ℂ) * Complex.I) *
          (besselJZ n x : ℂ) else 0) := by
    funext z
    by_cases hz : z = n
    · subst z
      simp only [ite_true]
      rw [show n - n - 1 = (-1 : ℤ) by ring]
      simp only [zpow_neg_one]
      rw [show (fun w : ℂ => (besselJZ n x : ℂ) * w⁻¹) =
          (fun w : ℂ => (besselJZ n x : ℂ) * (w - 0)⁻¹) by simp]
      rw [circleIntegral.integral_const_mul,
        circleIntegral.integral_sub_center_inv _ hR.ne']
      ring
    · simp only [if_neg hz]
      rw [show (fun w : ℂ => (besselJZ z x : ℂ) * w ^ (z - n - 1)) =
          (fun w : ℂ => (besselJZ z x : ℂ) * (w - 0) ^ (z - n - 1)) by simp]
      rw [circleIntegral.integral_const_mul,
        circleIntegral.integral_sub_zpow_of_ne (by omega : z - n - 1 ≠ -1)]
      simp
  rw [← hinterchange.tsum_eq, hsingle, tsum_ite_eq]


/-- Exponentialtilting bound from an arbitrary positive circle radius. -/
theorem norm_besselJZ_le_circle (n : ℤ) (x R C : ℝ) (hR : 0 < R)
    (hC : ∀ w ∈ Metric.sphere (0 : ℂ) R,
      ‖Complex.exp ((x : ℂ) / 2 * (w - w⁻¹))‖ ≤ C) :
    ‖besselJZ n x‖ ≤ R ^ (-n) * C := by
  have hi := circleIntegral.norm_integral_le_of_norm_le_const
    (f := fun w : ℂ => Complex.exp ((x : ℂ) / 2 * (w - w⁻¹)) * w ^ (-n - 1))
    (c := (0 : ℂ)) (R := R) (C := C * R ^ (-n - 1)) hR.le (by
      intro w hw
      have hwR : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hw
      rw [norm_mul, norm_zpow, hwR]
      exact mul_le_mul_of_nonneg_right (hC w hw) (by positivity))
  have heq := congrArg norm (circleIntegral_besselCoefficient n x R hR)
  have hmain : 2 * Real.pi * ‖besselJZ n x‖ ≤
      2 * Real.pi * (R ^ (-n) * C) := by
    calc
      2 * Real.pi * ‖besselJZ n x‖ =
          ‖(2 * (Real.pi : ℂ) * Complex.I) * (besselJZ n x : ℂ)‖ := by
            simp [Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos Real.pi_pos]
      _ = ‖∮ w in C(0, R),
          Complex.exp ((x : ℂ) / 2 * (w - w⁻¹)) * w ^ (-n - 1)‖ := heq.symm
      _ ≤ 2 * Real.pi * R * (C * R ^ (-n - 1)) := hi
      _ = 2 * Real.pi * (R ^ (-n) * C) := by
        have hpow : R * R ^ (-n - 1) = R ^ (-n) := by
          rw [show -n = 1 + (-n - 1) by ring, zpow_add₀ hR.ne']
          simp
        rw [show 2 * Real.pi * R * (C * R ^ (-n - 1)) =
          2 * Real.pi * (C * (R * R ^ (-n - 1))) by ring, hpow]
        ring
  exact le_of_mul_le_mul_left hmain (by positivity : 0 < 2 * Real.pi)


/-- Exponential tilting of the Bessel coefficients on the circle of radius
`exp v`.  For positive order this is the classical bound
`|J_n(2t)| ≤ exp (2t*sinh v - n*v)`. -/
theorem norm_besselJZ_two_mul_le_exp (n : ℤ) {t v : ℝ}
    (ht : 0 ≤ t) (hv : 0 ≤ v) :
    ‖besselJZ n (2 * t)‖ ≤ Real.exp (2 * t * Real.sinh v - (n : ℝ) * v) := by
  have hR : 0 < Real.exp v := Real.exp_pos v
  have hdiff : 0 ≤ Real.exp v - Real.exp (-v) := by
    rw [Real.exp_neg]
    have h1 : 1 ≤ Real.exp v := Real.one_le_exp hv
    have hi : (Real.exp v)⁻¹ ≤ 1 := (inv_le_one₀ hR).2 h1
    linarith
  have hC : ∀ w ∈ Metric.sphere (0 : ℂ) (Real.exp v),
      ‖Complex.exp (((2 * t : ℝ) : ℂ) / 2 * (w - w⁻¹))‖ ≤
        Real.exp (2 * t * Real.sinh v) := by
    intro w hw
    rw [← abs_of_pos hR, ← range_circleMap] at hw
    rcases hw with ⟨θ, rfl⟩
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre :
        (((2 * t : ℝ) : ℂ) / 2 *
          (circleMap 0 (Real.exp v) θ - (circleMap 0 (Real.exp v) θ)⁻¹)).re =
            t * (Real.exp v - Real.exp (-v)) * Real.cos θ := by
      rw [circleMap_zero_inv]
      simp only [Complex.mul_re, Complex.sub_re, circleMap_zero_re, Real.cos_neg,
        Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
      norm_num
      rw [← Real.exp_neg]
      ring
    rw [hre]
    have hcos : (Real.exp v - Real.exp (-v)) * Real.cos θ ≤
        Real.exp v - Real.exp (-v) :=
      mul_le_of_le_one_right hdiff (Real.cos_le_one θ)
    have hmul := mul_le_mul_of_nonneg_left hcos ht
    rw [Real.sinh_eq]
    calc
      t * (Real.exp v - Real.exp (-v)) * Real.cos θ ≤
          t * (Real.exp v - Real.exp (-v)) := by simpa only [mul_assoc] using hmul
      _ = 2 * t * ((Real.exp v - Real.exp (-v)) / 2) := by ring
  have h := norm_besselJZ_le_circle n (2 * t) (Real.exp v)
    (Real.exp (2 * t * Real.sinh v)) hR hC
  calc
    ‖besselJZ n (2 * t)‖ ≤
        (Real.exp v) ^ (-n) * Real.exp (2 * t * Real.sinh v) := h
    _ = Real.exp (2 * t * Real.sinh v - (n : ℝ) * v) := by
      rw [show (Real.exp v) ^ (-n) = Real.exp (-(n : ℝ) * v) by
        rw [show -(n : ℝ) * v = v * ((-n : ℤ) : ℝ) by push_cast; ring,
          Real.exp_mul]
        exact (Real.rpow_intCast (Real.exp v) (-n)).symm]
      rw [← Real.exp_add]
      congr 1
      ring


/-- A cubic remainder bound for `sinh` on `[0,1]`, obtained from the
third-order exponential remainder estimate after cancellation of the even
terms. -/
lemma sinh_sub_self_le_two_ninths_cube {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    Real.sinh v - v ≤ (2 / 9 : ℝ) * v ^ 3 := by
  have hvabs : |v| ≤ 1 := by rw [abs_of_nonneg hv]; exact hv1
  have hnvabs : |-v| ≤ 1 := by simpa using hvabs
  have hp := Real.exp_bound hvabs (n := 3) (by norm_num)
  have hm := Real.exp_bound hnvabs (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hp hm
  rw [abs_le] at hp hm
  rw [abs_of_nonneg hv] at hp hm
  have hrep : Real.sinh v - v =
      ((Real.exp v - (1 + v + v ^ 2 / 2)) -
        (Real.exp (-v) - (1 - v + v ^ 2 / 2))) / 2 := by
    rw [Real.sinh_eq]
    ring
  rw [hrep]
  have hp' : Real.exp v - (1 + v + v ^ 2 / 2) ≤ (2 / 9 : ℝ) * v ^ 3 := by
    linarith [hp.2]
  have hm' : -(2 / 9 : ℝ) * v ^ 3 ≤ Real.exp (-v) - (1 - v + v ^ 2 / 2) := by
    linarith [hm.1]
  linarith

lemma cosh_one_lt_two : Real.cosh 1 < 2 := by
  apply (Real.cosh_le_exp_half_sq 1).trans_lt
  have he := Real.exp_bound' (x := (1 : ℝ) / 2) (by norm_num) (by norm_num)
    (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he ⊢
  linarith

lemma sinh_one_lt_two : Real.sinh 1 < 2 :=
  (Real.sinh_lt_cosh 1).trans cosh_one_lt_two

/-- **Exponential Bessel tail on both sides of the edge regime.**  If
`d = k - 2t > 0`, then `|J_k(2t)|` is bounded by
`exp (-(1/4) * min d (d * sqrt (d/t)))`.  The second argument of the minimum
is `d^(3/2) / sqrt t`; it is dominant in the near-edge regime. -/
theorem norm_besselJ_two_mul_le_near_far (k : ℕ) {t : ℝ} (ht : 0 < t)
    (hk : 2 * t < (k : ℝ)) :
    ‖besselJ k (2 * t)‖ ≤
      Real.exp (-(1 / 4 : ℝ) *
        min ((k : ℝ) - 2 * t)
          (((k : ℝ) - 2 * t) * Real.sqrt (((k : ℝ) - 2 * t) / t))) := by
  let d : ℝ := (k : ℝ) - 2 * t
  have hd : 0 < d := by dsimp [d]; linarith
  have hk' : (k : ℝ) = 2 * t + d := by dsimp [d]; ring
  by_cases hfar : 4 * t ≤ d
  · have hJ := norm_besselJZ_two_mul_le_exp (k : ℤ) ht.le (v := 1) zero_le_one
    simp only [Int.cast_natCast, mul_one] at hJ
    have hs := mul_le_mul_of_nonneg_left sinh_one_lt_two.le
      (show 0 ≤ 2 * t by positivity)
    have hexponent : 2 * t * Real.sinh 1 - (k : ℝ) * 1 ≤ -d / 2 := by
      rw [hk']
      nlinarith
    have hmin : min d (d * Real.sqrt (d / t)) ≤ d := min_le_left _ _
    have hcoef : -d / 2 ≤ -(1 / 4 : ℝ) * min d (d * Real.sqrt (d / t)) := by
      nlinarith
    apply hJ.trans
    apply Real.exp_le_exp.mpr
    simpa only [d, mul_one] using hexponent.trans hcoef
  · have hdlt : d < 4 * t := lt_of_not_ge hfar
    let v : ℝ := Real.sqrt (d / (4 * t))
    have hratio0 : 0 ≤ d / (4 * t) := by positivity
    have hratio1 : d / (4 * t) ≤ 1 := by
      apply (div_le_one (by positivity)).2
      linarith
    have hv : 0 ≤ v := Real.sqrt_nonneg _
    have hv1 : v ≤ 1 := by
      dsimp [v]
      exact Real.sqrt_le_one.mpr hratio1
    have hv_sq : v ^ 2 = d / (4 * t) := by
      dsimp [v]
      exact Real.sq_sqrt hratio0
    have hv_eq : v = (1 / 2 : ℝ) * Real.sqrt (d / t) := by
      dsimp [v]
      rw [show 4 * t = 2 ^ 2 * t by ring]
      rw [show d / (2 ^ 2 * t) = (d / t) / 2 ^ 2 by field_simp]
      rw [Real.sqrt_div (by positivity : 0 ≤ d / t),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hJ := norm_besselJZ_two_mul_le_exp (k : ℤ) ht.le hv
    simp only [Int.cast_natCast] at hJ
    have hs := sinh_sub_self_le_two_ninths_cube hv hv1
    have hv3 : v ^ 3 = (d / (4 * t)) * v := by
      calc
        v ^ 3 = v ^ 2 * v := by ring
        _ = (d / (4 * t)) * v := by rw [hv_sq]
    have hexponent : 2 * t * Real.sinh v - (k : ℝ) * v ≤
        -(4 / 9 : ℝ) * (d * Real.sqrt (d / t)) := by
      calc
        2 * t * Real.sinh v - (k : ℝ) * v =
            2 * t * (Real.sinh v - v) - d * v := by rw [hk']; ring
        _ ≤ 2 * t * ((2 / 9 : ℝ) * v ^ 3) - d * v := by
          have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * t by positivity)
          nlinarith
        _ = -(8 / 9 : ℝ) * (d * v) := by
          rw [hv3]
          field_simp [ht.ne']
          ring
        _ = -(4 / 9 : ℝ) * (d * Real.sqrt (d / t)) := by
          rw [hv_eq]
          ring
    have hq : 0 ≤ d * Real.sqrt (d / t) :=
      mul_nonneg hd.le (Real.sqrt_nonneg _)
    have hmin : min d (d * Real.sqrt (d / t)) ≤ d * Real.sqrt (d / t) :=
      min_le_right _ _
    have hcoef : -(4 / 9 : ℝ) * (d * Real.sqrt (d / t)) ≤
        -(1 / 4 : ℝ) * min d (d * Real.sqrt (d / t)) := by
      nlinarith
    apply hJ.trans
    apply Real.exp_le_exp.mpr
    simpa only [d] using hexponent.trans hcoef


/-- Integer-order form of the near/far exponential tail, using the negative
order symmetry `J_(-k) = (-1)^k J_k`. -/
theorem norm_besselJZ_two_mul_le_near_far (z : ℤ) {t : ℝ} (ht : 0 < t)
    (hz : 2 * t < |(z : ℝ)|) :
    ‖besselJZ z (2 * t)‖ ≤
      Real.exp (-(1 / 4 : ℝ) *
        min (|(z : ℝ)| - 2 * t)
          ((|(z : ℝ)| - 2 * t) * Real.sqrt ((|(z : ℝ)| - 2 * t) / t))) := by
  cases z with
  | ofNat k =>
      change ‖besselJ k (2 * t)‖ ≤ _
      simpa using norm_besselJ_two_mul_le_near_far k ht (by simpa using hz)
  | negSucc n =>
      have hcast : |((Int.negSucc n : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
        rw [Int.cast_negSucc]
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity)]
      have hk : 2 * t < ((n + 1 : ℕ) : ℝ) := by
        rwa [hcast] at hz
      have h := norm_besselJ_two_mul_le_near_far (n + 1) ht hk
      rw [hcast, besselJZ_negSucc, norm_mul]
      simpa using h


/-- In the far regime `4t ≤ k`, the minimum in the near/far estimate is the
linear exponent `k - 2t`. -/
lemma norm_besselJ_two_mul_le_exp_linear (k : ℕ) {t : ℝ} (ht : 0 < t)
    (hk : 4 * t ≤ (k : ℝ)) :
    ‖besselJ k (2 * t)‖ ≤ Real.exp (-((k : ℝ) - 2 * t) / 4) := by
  have hk' : 2 * t < (k : ℝ) := by linarith
  have h := norm_besselJ_two_mul_le_near_far k ht hk'
  let d : ℝ := (k : ℝ) - 2 * t
  have hd : 0 < d := by dsimp [d]; linarith
  have hdt : 1 ≤ d / t := by
    apply (le_div_iff₀ ht).2
    dsimp [d]
    linarith
  have hsqrt : 1 ≤ Real.sqrt (d / t) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (d / t) := Real.sqrt_le_sqrt hdt
  have hmin : min d (d * Real.sqrt (d / t)) = d := by
    apply min_eq_left
    have hd0 := hd.le
    nlinarith
  apply h.trans
  apply Real.exp_le_exp.mpr
  dsimp only [d] at hmin ⊢
  rw [hmin]
  ring_nf
  exact le_rfl


/-- Squared far-tail bound for a shifted Bessel order. -/
lemma besselJ_sq_shift_far_le (N n : ℕ) {t : ℝ} (ht : 0 < t)
    (hN : 4 * t ≤ (N : ℝ)) :
    ‖besselJ (N + n) (2 * t)‖ ^ 2 ≤
      Real.exp (-((N : ℝ) - 2 * t) / 2) * Real.exp (-(n : ℝ) / 2) := by
  have hk : 4 * t ≤ ((N + n : ℕ) : ℝ) := by
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have h := norm_besselJ_two_mul_le_exp_linear (N + n) ht hk
  calc
    ‖besselJ (N + n) (2 * t)‖ ^ 2 ≤
        (Real.exp (-(((N + n : ℕ) : ℝ) - 2 * t) / 4)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).2 h
    _ = Real.exp (-((N : ℝ) - 2 * t) / 2) * Real.exp (-(n : ℝ) / 2) := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring

/-- Summability of squared Bessel values above any order `N ≥ 4t`, with an
explicit geometric majorant. -/
theorem summable_besselJ_sq_shift_far (N : ℕ) {t : ℝ} (ht : 0 < t)
    (hN : 4 * t ≤ (N : ℝ)) :
    Summable (fun n : ℕ => ‖besselJ (N + n) (2 * t)‖ ^ 2) := by
  have hs : Summable (fun n : ℕ => Real.exp (-(n : ℝ) / 2)) := by
    have h := Real.summable_exp_nat_mul_iff.mpr
      (show (-(1 / 2 : ℝ)) < 0 by norm_num)
    apply h.congr
    intro n
    congr 1
    ring
  have hg := hs.mul_left (Real.exp (-((N : ℝ) - 2 * t) / 2))
  exact hg.of_nonneg_of_le (fun n => sq_nonneg _)
    (fun n => besselJ_sq_shift_far_le N n ht hN)

/-- The shifted squared Bessel tail is at most a constant times
`exp (-(N - 2t)/2)`. -/
theorem tsum_besselJ_sq_shift_far_le (N : ℕ) {t : ℝ} (ht : 0 < t)
    (hN : 4 * t ≤ (N : ℝ)) :
    (∑' n : ℕ, ‖besselJ (N + n) (2 * t)‖ ^ 2) ≤
      Real.exp (-((N : ℝ) - 2 * t) / 2) * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
  have hs : Summable (fun n : ℕ => Real.exp (-(n : ℝ) / 2)) := by
    have h := Real.summable_exp_nat_mul_iff.mpr
      (show (-(1 / 2 : ℝ)) < 0 by norm_num)
    apply h.congr
    intro n
    congr 1
    ring
  have hg := hs.mul_left (Real.exp (-((N : ℝ) - 2 * t) / 2))
  calc
    (∑' n : ℕ, ‖besselJ (N + n) (2 * t)‖ ^ 2) ≤
        ∑' n : ℕ, Real.exp (-((N : ℝ) - 2 * t) / 2) * Real.exp (-(n : ℝ) / 2) :=
      Summable.tsum_le_tsum (fun n => besselJ_sq_shift_far_le N n ht hN)
        (summable_besselJ_sq_shift_far N ht hN) hg
    _ = Real.exp (-((N : ℝ) - 2 * t) / 2) * ∑' n : ℕ, Real.exp (-(n : ℝ) / 2) :=
      tsum_mul_left
    _ = Real.exp (-((N : ℝ) - 2 * t) / 2) * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
      congr 1
      have heq : (fun n : ℕ => Real.exp (-(n : ℝ) / 2)) =
          (fun n : ℕ => (Real.exp (-(1 / 2 : ℝ))) ^ n) := by
        funext n
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [heq]
      exact tsum_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))


/-- Parseval in single-term form: every integer-order Bessel square is at
most one. -/
theorem besselJZ_sq_le_one (z : ℤ) (x : ℝ) : besselJZ z x ^ 2 ≤ 1 := by
  have hs : Summable (fun k : ℤ => besselJZ k x ^ 2) := by
    simpa only [pow_two, add_zero] using summable_besselGramTerm 0 x
  have hle := hs.le_tsum z (fun k _ => sq_nonneg (besselJZ k x))
  have hsum : (∑' k : ℤ, besselJZ k x ^ 2) = 1 := by
    simpa only [besselGram, pow_two, add_zero] using besselGram_zero x
  rwa [hsum] at hle

theorem norm_besselJZ_le_one (z : ℤ) (x : ℝ) : ‖besselJZ z x‖ ≤ 1 := by
  have h := besselJZ_sq_le_one z x
  have hn := norm_nonneg (besselJZ z x)
  have hsq : ‖besselJZ z x‖ ^ 2 = besselJZ z x ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
  have hsquare : ‖besselJZ z x‖ ^ 2 ≤ 1 := by rwa [hsq]
  nlinarith

end LargestTypicalDegrees
