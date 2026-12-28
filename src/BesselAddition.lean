/-
Generalized Bessel addition/characteristic formula.
-/
import BesselCharacteristic

set_option maxHeartbeats 800000

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Fourier coefficient of a cosine-phase exponential. -/
lemma integral_exp_cos_neg_int (a c : ℝ) (n : ℤ) :
    (∫ θ in 0..2 * Real.pi,
      Complex.exp (((a * Real.cos (θ - c) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
      (2 * (Real.pi : ℂ)) * ((Complex.I ^ n) *
        Complex.exp (((-n : ℤ) : ℂ) * (c : ℂ) * Complex.I) * (besselJZ n a : ℂ)) := by
  let d : ℝ := Real.pi / 2 - c
  let H : ℝ → ℂ := fun z =>
    Complex.exp (((a * Real.sin z - (n : ℝ) * z : ℝ) : ℂ) * Complex.I)
  let K : ℂ := (Complex.I ^ n) * Complex.exp (((-n : ℤ) : ℂ) * (c : ℂ) * Complex.I)
  have hI : Complex.exp (((n : ℝ) * (Real.pi / 2) : ℝ) * Complex.I) = Complex.I ^ n := by
    rw [show (((n : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I =
      (n : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    rw [Complex.exp_int_mul]
    simp
  have hphase (θ : ℝ) :
      Complex.exp (((a * Real.cos (θ - c) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-n : ℤ) : ℂ) * (θ : ℂ) * Complex.I) = K * H (θ + d) := by
    have hcos : Real.cos (θ - c) = Real.sin (θ + d) := by
      rw [show θ + d = θ - c + Real.pi / 2 by dsimp [d]; ring,
        Real.sin_add_pi_div_two]
    rw [hcos]
    dsimp [H, K, d]
    rw [← hI, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hper : Function.Periodic H (2 * Real.pi) := by
    intro z
    dsimp [H]
    rw [Real.sin_add_two_pi]
    have hrewrite : a * Real.sin z - (n : ℝ) * (z + 2 * Real.pi) =
        (a * Real.sin z - (n : ℝ) * z) + ((-n : ℝ) * (2 * Real.pi)) := by ring
    rw [hrewrite]
    rw [show (((a * Real.sin z - (n : ℝ) * z) + ((-n : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) *
        Complex.I = (((a * Real.sin z - (n : ℝ) * z : ℝ) : ℂ) * Complex.I) +
          ((((-n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    rw [Complex.exp_add]
    have he : Complex.exp ((((-n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I (-n) using 1 <;> push_cast <;> ring
    rw [he, mul_one]
  rw [show (fun θ => Complex.exp (((a * Real.cos (θ - c) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((-n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
      (fun θ => K * H (θ + d)) from funext hphase]
  rw [intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * Real.pi) H d
  simp only [zero_add] at hcomp
  rw [hcomp]
  have heq : (∫ z in d..2 * Real.pi + d, H z) = ∫ z in 0..2 * Real.pi, H z := by
    have hperiod := hper.intervalIntegral_add_eq 0 d
    rw [show 2 * Real.pi + d = d + 2 * Real.pi by ring]
    simpa using hperiod.symm
  rw [heq]
  have hb : (∫ z in 0..2 * Real.pi, H z) =
      (2 * (Real.pi : ℂ)) * (besselJZ n a : ℂ) := by
    simpa only [H] using besselJZ_eq_two_pi_integral n a
  rw [hb]
  dsimp [K]
  ring

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- Generalized squared-Bessel addition formula, with an explicit phase. -/
theorem tsum_besselJZ_mul_shift_mul_exp (t u : ℝ) (n : ℤ) :
    (∑' k : ℤ, (besselJZ k (2 * t) : ℂ) * (besselJZ (k + n) (2 * t) : ℂ) *
      Complex.exp ((k : ℂ) * (u : ℂ) * Complex.I)) =
    (Complex.I ^ n) * Complex.exp (((-n : ℤ) : ℂ) * ((u / 2 : ℝ) : ℂ) * Complex.I) *
      (besselJZ n (PoissonMean.poissonArgument t u) : ℂ) := by
  let E : ℝ → ℂ := fun θ => Complex.exp (((-n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
  let F : (ℤ × ℤ) → ℝ → ℂ := fun p θ =>
    (((besselJZ p.1 (2 * t) : ℂ) * Complex.exp ((p.1 : ℂ) * (θ : ℂ) * Complex.I)) *
      ((besselJZ p.2 (2 * t) : ℂ) * Complex.exp ((p.2 : ℂ) * (-(θ - u) : ℝ) * Complex.I))) * E θ
  let bound : (ℤ × ℤ) → ℝ → ℝ := fun p _ =>
    ‖(besselJZ p.1 (2 * t) : ℂ)‖ * ‖(besselJZ p.2 (2 * t) : ℂ)‖
  have hprod (θ : ℝ) : HasSum (fun p => F p θ)
      ((Complex.exp (((2 * t) * Real.sin θ : ℝ) * Complex.I) *
        Complex.exp (((2 * t) * Real.sin (-(θ - u)) : ℝ) * Complex.I)) * E θ) := by
    have hA := hasSum_besselFourier (2 * t) θ
    have hB := hasSum_besselFourier (2 * t) (-(θ - u))
    have hs := summable_mul_of_summable_norm
      (hasSum_besselFourier (2 * t) θ).summable.norm
      (hasSum_besselFourier (2 * t) (-(θ - u))).summable.norm
    have h0 := hA.mul hB hs
    have h1 := h0.mul_right (E θ)
    simpa only [F] using h1
  have hnorm (p : ℤ × ℤ) (θ : ℝ) : ‖F p θ‖ = bound p θ := by
    dsimp [F, bound, E]
    rw [norm_mul, norm_mul, norm_mul, norm_mul,
      norm_exp_int_mul_ofReal_mul_I, norm_exp_int_mul_ofReal_mul_I]
    have he : ‖Complex.exp (((-n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
      convert Complex.norm_exp_ofReal_mul_I ((-n : ℝ) * θ) using 1
      push_cast
      ring
    rw [he]
    ring
  have hinterchange : HasSum (fun p => ∫ θ in 0..2 * Real.pi, F p θ)
      (∫ θ in 0..2 * Real.pi,
        (Complex.exp (((2 * t) * Real.sin θ : ℝ) * Complex.I) *
          Complex.exp (((2 * t) * Real.sin (-(θ - u)) : ℝ) * Complex.I)) * E θ) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (a := 0) (b := 2 * Real.pi) (F := F) bound
    · intro p
      exact (by fun_prop : Continuous (F p)).aestronglyMeasurable
    · intro p
      filter_upwards [] with θ hθ
      exact (hnorm p θ).le
    · filter_upwards [] with θ hθ
      apply (hprod θ).summable.norm.congr
      intro p
      exact hnorm p θ
    · dsimp [bound]
      exact intervalIntegrable_const
    · filter_upwards [] with θ hθ
      exact hprod θ
  have hfactor (r s : ℤ) (θ : ℝ) : F (r, s) θ =
      ((besselJZ r (2 * t) : ℂ) * (besselJZ s (2 * t) : ℂ) *
        Complex.exp ((s : ℂ) * (u : ℂ) * Complex.I)) *
        Complex.exp (((r - s - n : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    have hexp :
        Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp ((s : ℂ) * (-(θ - u) : ℝ) * Complex.I) *
          Complex.exp (((-n : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp ((s : ℂ) * (u : ℂ) * Complex.I) *
          Complex.exp (((r - s - n : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    dsimp [F, E]
    calc
      _ = ((besselJZ r (2 * t) : ℂ) * (besselJZ s (2 * t) : ℂ)) *
          (Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp ((s : ℂ) * (-(θ - u) : ℝ) * Complex.I) *
            Complex.exp (((-n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by ring
      _ = ((besselJZ r (2 * t) : ℂ) * (besselJZ s (2 * t) : ℂ)) *
          (Complex.exp ((s : ℂ) * (u : ℂ) * Complex.I) *
            Complex.exp (((r - s - n : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by rw [hexp]
      _ = _ := by ring
  have hinner (s : ℤ) :
      (∑' r : ℤ, ∫ θ in 0..2 * Real.pi, F (r, s) θ) =
        (2 * (Real.pi : ℂ)) * ((besselJZ (s + n) (2 * t) : ℂ) *
          (besselJZ s (2 * t) : ℂ) * Complex.exp ((s : ℂ) * (u : ℂ) * Complex.I)) := by
    calc
      (∑' r : ℤ, ∫ θ in 0..2 * Real.pi, F (r, s) θ) =
          ∑' r : ℤ, if r = s + n then
            (2 * (Real.pi : ℂ)) * ((besselJZ (s + n) (2 * t) : ℂ) *
              (besselJZ s (2 * t) : ℂ) * Complex.exp ((s : ℂ) * (u : ℂ) * Complex.I)) else 0 := by
        apply tsum_congr
        intro r
        simp_rw [hfactor]
        rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_ofReal_mul_I]
        by_cases hrs : r = s + n
        · subst r
          simp [pow_two]
          ring
        · have hdiff : r - s - n ≠ 0 := by omega
          simp [hrs, hdiff]
      _ = (2 * (Real.pi : ℂ)) * ((besselJZ (s + n) (2 * t) : ℂ) *
          (besselJZ s (2 * t) : ℂ) * Complex.exp ((s : ℂ) * (u : ℂ) * Complex.I)) := by
        simpa using (tsum_ite_eq' (s + n) (fun _ : ℤ =>
          (2 * (Real.pi : ℂ)) * ((besselJZ (s + n) (2 * t) : ℂ) *
            (besselJZ s (2 * t) : ℂ) * Complex.exp ((s : ℂ) * (u : ℂ) * Complex.I))))
  have hdouble :
      (∑' p : ℤ × ℤ, ∫ θ in 0..2 * Real.pi, F p θ) =
        (2 * (Real.pi : ℂ)) * (∑' s : ℤ, (besselJZ (s + n) (2 * t) : ℂ) *
          (besselJZ s (2 * t) : ℂ) * Complex.exp ((s : ℂ) * (u : ℂ) * Complex.I)) := by
    rw [hinterchange.summable.tsum_prod, ← hinterchange.summable.tsum_comm]
    simp_rw [hinner]
    rw [tsum_mul_left]
  have hreal (θ : ℝ) :
      (2 * t) * Real.sin θ + (2 * t) * (-Real.sin (θ - u)) =
        PoissonMean.poissonArgument t u * Real.cos (θ - u / 2) := by
    calc
      (2 * t) * Real.sin θ + (2 * t) * (-Real.sin (θ - u)) =
          (2 * t) * (Real.sin θ - Real.sin (θ - u)) := by ring
      _ = (2 * t) * (2 * Real.sin ((θ - (θ - u)) / 2) *
          Real.cos ((θ + (θ - u)) / 2)) := by rw [Real.sin_sub_sin]
      _ = PoissonMean.poissonArgument t u * Real.cos (θ - u / 2) := by
        rw [show (θ - (θ - u)) / 2 = u / 2 by ring,
          show (θ + (θ - u)) / 2 = θ - u / 2 by ring]
        dsimp [PoissonMean.poissonArgument]
        ring
  have hrhs :
      (∫ θ in 0..2 * Real.pi,
        (Complex.exp (((2 * t) * Real.sin θ : ℝ) * Complex.I) *
          Complex.exp (((2 * t) * Real.sin (-(θ - u)) : ℝ) * Complex.I)) * E θ) =
        (2 * (Real.pi : ℂ)) * ((Complex.I ^ n) *
          Complex.exp (((-n : ℤ) : ℂ) * ((u / 2 : ℝ) : ℂ) * Complex.I) *
            (besselJZ n (PoissonMean.poissonArgument t u) : ℂ)) := by
    rw [← integral_exp_cos_neg_int (PoissonMean.poissonArgument t u) (u / 2) n]
    apply intervalIntegral.integral_congr
    intro θ _
    change (Complex.exp (((2 * t) * Real.sin θ : ℝ) * Complex.I) *
      Complex.exp (((2 * t) * Real.sin (-(θ - u)) : ℝ) * Complex.I)) * E θ = _
    rw [Real.sin_neg, ← Complex.exp_add]
    dsimp [E]
    rw [← Complex.exp_add]
    conv_rhs => rw [← Complex.exp_add]
    apply congrArg (fun z : ℂ => Complex.exp z)
    have hreal' : 2 * t * Real.sin θ - 2 * t * Real.sin (θ - u) =
        PoissonMean.poissonArgument t u * Real.cos (θ - u / 2) := by
      linarith [hreal θ]
    have hrealC := congrArg (fun r : ℝ => (r : ℂ) * Complex.I) (hreal')
    norm_cast at hrealC ⊢
    have hneg : (((2 * t) * (-Real.sin (θ - u)) : ℝ) : ℂ) =
        -(((2 * t) * Real.sin (θ - u) : ℝ) : ℂ) := by push_cast; ring
    rw [hneg]
    have hsub : (((2 * t) * Real.sin θ - (2 * t) * Real.sin (θ - u) : ℝ) : ℂ) =
        (((2 * t) * Real.sin θ : ℝ) : ℂ) - (((2 * t) * Real.sin (θ - u) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hsub] at hrealC
    linear_combination hrealC
  have hfinal := hinterchange.tsum_eq.trans hrhs
  have hmain := hdouble.symm.trans hfinal
  have hmain' := hmain
  apply mul_left_cancel₀ (show (2 * (Real.pi : ℂ)) ≠ 0 by
    exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
  rw [show (∑' k : ℤ, (besselJZ k (2 * t) : ℂ) * (besselJZ (k + n) (2 * t) : ℂ) *
      Complex.exp ((k : ℂ) * (u : ℂ) * Complex.I)) =
      ∑' s : ℤ, (besselJZ (s + n) (2 * t) : ℂ) * (besselJZ s (2 * t) : ℂ) *
        Complex.exp ((s : ℂ) * (u : ℂ) * Complex.I) by
    apply tsum_congr
    intro k
    ring]
  exact hmain'

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- Negative argument of a nonnegative-order Bessel function. -/
theorem besselJ_neg (n : ℕ) (x : ℝ) : besselJ n (-x) = (-1 : ℝ) ^ n * besselJ n x := by
  have hterm (m : ℕ) : besselTerm n (-x) m = (-1 : ℝ) ^ n * besselTerm n x m := by
    unfold besselTerm
    have hpow : (-1 : ℝ) ^ (2 * m + n) = (-1 : ℝ) ^ n := by
      rw [pow_add, pow_mul]
      simp
    have hx : (-x / 2) ^ (2 * m + n) = (-1 : ℝ) ^ n * (x / 2) ^ (2 * m + n) := by
      rw [show -x / 2 = -(x / 2) by ring, neg_pow, hpow]
    rw [hx]
    ring
  unfold besselJ
  simp_rw [hterm, tsum_mul_left]

/-- Integer-order Bessel parity in the argument and order simultaneously. -/
theorem besselJZ_neg_arg (z : ℤ) (x : ℝ) : besselJZ z (-x) = besselJZ (-z) x := by
  cases z with
  | ofNat n =>
      change besselJ n (-x) = besselJZ (-(n : ℤ)) x
      rw [besselJ_neg, besselJZ_neg_natCast]
  | negSucc n =>
      change (-1 : ℝ) ^ (n + 1) * besselJ (n + 1) (-x) = besselJ (n + 1) x
      rw [besselJ_neg]
      rw [← mul_assoc, ← pow_two, ← pow_mul,
        show (n + 1) * 2 = 2 * (n + 1) by omega, pow_mul]
      simp

/-- Entrywise kernel obtained by conjugating the diagonal phase by the two
Bessel shifts. -/
noncomputable def besselConjugateKernel (t u : ℝ) (i j : ℤ) : ℂ :=
  ∑' k : ℤ, (besselJZ (i - k) (-2 * t) : ℂ) *
    Complex.exp ((k : ℂ) * (u : ℂ) * Complex.I) * (besselJZ (k - j) (2 * t) : ℂ)

/-- Exact evaluation of the conjugated Bessel kernel. -/
theorem besselConjugateKernel_eq (t u : ℝ) (i j : ℤ) :
    besselConjugateKernel t u i j =
      Complex.exp ((i : ℂ) * (u : ℂ) * Complex.I) * (Complex.I ^ (i - j)) *
        Complex.exp (((-(i - j) : ℤ) : ℂ) * ((u / 2 : ℝ) : ℂ) * Complex.I) *
          (besselJZ (i - j) (PoissonMean.poissonArgument t u) : ℂ) := by
  let n : ℤ := i - j
  let A : ℤ → ℂ := fun a => (besselJZ a (2 * t) : ℂ) *
    (besselJZ (a + n) (2 * t) : ℂ) * Complex.exp ((a : ℂ) * (u : ℂ) * Complex.I)
  have hpoint (a : ℤ) :
      (besselJZ (i - (a + i)) (-2 * t) : ℂ) *
        Complex.exp (((a + i : ℤ) : ℂ) * (u : ℂ) * Complex.I) *
        (besselJZ ((a + i) - j) (2 * t) : ℂ) =
      Complex.exp ((i : ℂ) * (u : ℂ) * Complex.I) * A a := by
    have hfirst : besselJZ (i - (a + i)) (-2 * t) = besselJZ a (2 * t) := by
      rw [show i - (a + i) = -a by ring]
      convert besselJZ_neg_arg (-a) (2 * t) using 1 <;> ring
    rw [hfirst]
    have hsecond : (a + i) - j = a + n := by dsimp [n]; ring
    rw [hsecond]
    dsimp [A]
    rw [show ((a + i : ℤ) : ℂ) * (u : ℂ) * Complex.I =
      (i : ℂ) * (u : ℂ) * Complex.I + (a : ℂ) * (u : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_add]
    ring
  have hre := (Equiv.addRight i).tsum_eq (fun k : ℤ =>
    (besselJZ (i - k) (-2 * t) : ℂ) * Complex.exp ((k : ℂ) * (u : ℂ) * Complex.I) *
      (besselJZ (k - j) (2 * t) : ℂ))
  change _ = Complex.exp ((i : ℂ) * (u : ℂ) * Complex.I) * (Complex.I ^ n) *
    Complex.exp (((-n : ℤ) : ℂ) * ((u / 2 : ℝ) : ℂ) * Complex.I) * _
  unfold besselConjugateKernel
  rw [← hre]
  simp only [Equiv.coe_addRight]
  simp_rw [hpoint]
  rw [tsum_mul_left, tsum_besselJZ_mul_shift_mul_exp]
  dsimp [A, n]
  ring

/-- The conjugated kernel has the advertised Bessel modulus. -/
theorem norm_besselConjugateKernel (t u : ℝ) (i j : ℤ) :
    ‖besselConjugateKernel t u i j‖ = |besselJZ (i - j) (PoissonMean.poissonArgument t u)| := by
  rw [besselConjugateKernel_eq]
  rw [norm_mul, norm_mul, norm_mul, norm_zpow, Complex.norm_I,
    norm_exp_int_mul_ofReal_mul_I]
  have he : ‖Complex.exp (((-(i - j) : ℤ) : ℂ) * ((u / 2 : ℝ) : ℂ) * Complex.I)‖ = 1 := by
    convert Complex.norm_exp_ofReal_mul_I ((-(i - j) : ℝ) * (u / 2)) using 1
    push_cast
    ring
  rw [he]
  simp [Real.norm_eq_abs]

end LargestTypicalDegrees
