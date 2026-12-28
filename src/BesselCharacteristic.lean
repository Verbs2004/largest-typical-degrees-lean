/-
The characteristic function of the squared-Bessel distribution.

Two absolutely convergent Jacobi--Anger series are multiplied and integrated
term by term.  This proves the Fourier identity used in the Poissonized mean
profile comparison; it is not taken as a Parseval hypothesis.
-/
import BesselFourierComparison

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Orthogonality of the integer complex exponentials on one full period. -/
lemma integral_exp_int_mul_ofReal_mul_I (k : ℤ) :
    (∫ θ in 0..2 * Real.pi,
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
      if k = 0 then 2 * (Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp
  · have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    let G : ℝ → ℂ := fun θ =>
      Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) / ((k : ℂ) * Complex.I)
    have hderiv (θ : ℝ) : HasDerivAt G
        (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) θ := by
      have hr : HasDerivAt (fun y : ℝ => (k : ℂ) * (y : ℂ) * Complex.I)
          ((k : ℂ) * Complex.I) θ := by
        have h := (((hasDerivAt_id θ).ofReal_comp.const_mul (k : ℂ)).mul_const
          Complex.I)
        norm_num at h
        exact h
      have h := hr.cexp.div_const ((k : ℂ) * Complex.I)
      simpa [G, hkC, Complex.I_ne_zero] using h
    have hcont : Continuous (fun θ : ℝ =>
        Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) := by fun_prop
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := 2 * Real.pi) (f := G)
      (f' := fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))
      (fun θ _ => hderiv θ) (hcont.intervalIntegrable _ _)
    rw [if_neg hk, hi]
    have he : Complex.exp ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I k using 1
      push_cast
      ring
    dsimp [G]
    push_cast at he
    push_cast
    rw [he]
    field_simp [hkC, Complex.I_ne_zero]
    simp

/-- A cosine-phase full-period integral is the zero-order Bessel function. -/
lemma integral_exp_cos_eq_two_pi_besselJ_zero (a c : ℝ) :
    (∫ θ in 0..2 * Real.pi,
      Complex.exp (((a * Real.cos (θ - c) : ℝ) : ℂ) * Complex.I)) =
      (2 * (Real.pi : ℂ)) * (besselJ 0 a : ℂ) := by
  let H : ℝ → ℂ := fun z => Complex.exp (((a * Real.sin z : ℝ) : ℂ) * Complex.I)
  let d : ℝ := Real.pi / 2 - c
  have hper : Function.Periodic H (2 * Real.pi) := by
    intro z
    dsimp [H]
    rw [Real.sin_add_two_pi]
  have hshift : (∫ θ in 0..2 * Real.pi,
      Complex.exp (((a * Real.cos (θ - c) : ℝ) : ℂ) * Complex.I)) =
      ∫ z in d..2 * Real.pi + d, H z := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (a := 0) (b := 2 * Real.pi) H d
    simp only [zero_add] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp [H, d]
    rw [show Real.sin (θ + (Real.pi / 2 - c)) = Real.cos (θ - c) by
      rw [show θ + (Real.pi / 2 - c) = θ - c + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two]]
  rw [hshift]
  have hperiod := hper.intervalIntegral_add_eq 0 d
  have heq : (∫ z in d..2 * Real.pi + d, H z) =
      ∫ z in 0..2 * Real.pi, H z := by
    rw [show 2 * Real.pi + d = d + 2 * Real.pi by ring]
    simpa using hperiod.symm
  rw [heq]
  simpa only [H, besselJZ, Int.cast_zero, Complex.ofReal_zero,
    zero_mul, sub_zero] using besselJZ_eq_two_pi_integral (0 : ℤ) a

/-- The complex exponential with an integer-frequency/real-time product has
norm one. -/
lemma norm_exp_int_mul_ofReal_mul_I (k : ℤ) (θ : ℝ) :
    ‖Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
  convert Complex.norm_exp_ofReal_mul_I ((k : ℝ) * θ) using 1
  push_cast
  ring

/-- **Characteristic function of the squared-Bessel law.**  The left side is
`∑ᵣ Jᵣ(2t)² exp(iru)`, and the right side is the paper's `J₀(a)` with
`a = 4t sin(u/2)`. -/
theorem tsum_besselJZ_sq_mul_exp (t u : ℝ) :
    (∑' r : ℤ, (besselJZ r (2 * t) : ℂ) ^ 2 *
      Complex.exp ((r : ℂ) * (u : ℂ) * Complex.I)) =
      (besselJ 0 (PoissonMean.poissonArgument t u) : ℂ) := by
  let F : (ℤ × ℤ) → ℝ → ℂ := fun p θ =>
    ((besselJZ p.1 (2 * t) : ℂ) *
      Complex.exp ((p.1 : ℂ) * (θ : ℂ) * Complex.I)) *
    ((besselJZ p.2 (2 * t) : ℂ) *
      Complex.exp ((p.2 : ℂ) * (-(θ - u) : ℝ) * Complex.I))
  let bound : (ℤ × ℤ) → ℝ → ℝ := fun p _ =>
    ‖(besselJZ p.1 (2 * t) : ℂ)‖ * ‖(besselJZ p.2 (2 * t) : ℂ)‖
  have hprod (θ : ℝ) : HasSum (fun p => F p θ)
      (Complex.exp (((2 * t) * Real.sin θ : ℝ) * Complex.I) *
        Complex.exp (((2 * t) * Real.sin (-(θ - u)) : ℝ) * Complex.I)) := by
    have hA := hasSum_besselFourier (2 * t) θ
    have hB := hasSum_besselFourier (2 * t) (-(θ - u))
    have hs := summable_mul_of_summable_norm
      (hasSum_besselFourier (2 * t) θ).summable.norm
      (hasSum_besselFourier (2 * t) (-(θ - u))).summable.norm
    simpa only [F] using hA.mul hB hs
  have hnorm (p : ℤ × ℤ) (θ : ℝ) : ‖F p θ‖ = bound p θ := by
    dsimp [F, bound]
    rw [norm_mul, norm_mul, norm_mul,
      norm_exp_int_mul_ofReal_mul_I, norm_exp_int_mul_ofReal_mul_I]
    ring
  have hinterchange : HasSum
      (fun p => ∫ θ in 0..2 * Real.pi, F p θ)
      (∫ θ in 0..2 * Real.pi,
        Complex.exp (((2 * t) * Real.sin θ : ℝ) * Complex.I) *
          Complex.exp (((2 * t) * Real.sin (-(θ - u)) : ℝ) * Complex.I)) := by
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
        Complex.exp (((r - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    dsimp [F]
    have hexp :
        Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp ((s : ℂ) * (-(θ - u) : ℝ) * Complex.I) =
        Complex.exp ((s : ℂ) * (u : ℂ) * Complex.I) *
          Complex.exp (((r - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [show (besselJZ r (2 * t) : ℂ) *
          Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) *
          ((besselJZ s (2 * t) : ℂ) *
            Complex.exp ((s : ℂ) * (-(θ - u) : ℝ) * Complex.I)) =
        (besselJZ r (2 * t) : ℂ) * (besselJZ s (2 * t) : ℂ) *
          (Complex.exp ((r : ℂ) * (θ : ℂ) * Complex.I) *
            Complex.exp ((s : ℂ) * (-(θ - u) : ℝ) * Complex.I)) by ring,
      hexp]
    ring
  have hinner (r : ℤ) :
      (∑' s : ℤ, ∫ θ in 0..2 * Real.pi, F (r, s) θ) =
        (2 * (Real.pi : ℂ)) * ((besselJZ r (2 * t) : ℂ) ^ 2 *
          Complex.exp ((r : ℂ) * (u : ℂ) * Complex.I)) := by
    calc
      (∑' s : ℤ, ∫ θ in 0..2 * Real.pi, F (r, s) θ) =
          ∑' s : ℤ, if r = s then
            (2 * (Real.pi : ℂ)) * ((besselJZ r (2 * t) : ℂ) ^ 2 *
              Complex.exp ((r : ℂ) * (u : ℂ) * Complex.I)) else 0 := by
        apply tsum_congr
        intro s
        simp_rw [hfactor]
        rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_ofReal_mul_I]
        by_cases hrs : r = s
        · subst s
          simp [pow_two]
          ring
        · have hdiff : r - s ≠ 0 := sub_ne_zero.mpr hrs
          simp [hrs, hdiff]
      _ = (2 * (Real.pi : ℂ)) * ((besselJZ r (2 * t) : ℂ) ^ 2 *
          Complex.exp ((r : ℂ) * (u : ℂ) * Complex.I)) := by
        simpa using (tsum_ite_eq' r (fun _ : ℤ =>
          (2 * (Real.pi : ℂ)) * ((besselJZ r (2 * t) : ℂ) ^ 2 *
            Complex.exp ((r : ℂ) * (u : ℂ) * Complex.I))))
  have hdouble :
      (∑' p : ℤ × ℤ, ∫ θ in 0..2 * Real.pi, F p θ) =
        (2 * (Real.pi : ℂ)) *
          (∑' r : ℤ, (besselJZ r (2 * t) : ℂ) ^ 2 *
            Complex.exp ((r : ℂ) * (u : ℂ) * Complex.I)) := by
    rw [hinterchange.summable.tsum_prod]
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
        Complex.exp (((2 * t) * Real.sin θ : ℝ) * Complex.I) *
          Complex.exp (((2 * t) * Real.sin (-(θ - u)) : ℝ) * Complex.I)) =
        (2 * (Real.pi : ℂ)) * (besselJ 0 (PoissonMean.poissonArgument t u) : ℂ) := by
    rw [← integral_exp_cos_eq_two_pi_besselJ_zero (PoissonMean.poissonArgument t u) (u / 2)]
    apply intervalIntegral.integral_congr
    intro θ _
    change Complex.exp (((2 * t) * Real.sin θ : ℝ) * Complex.I) *
      Complex.exp (((2 * t) * Real.sin (-(θ - u)) : ℝ) * Complex.I) = _
    rw [Real.sin_neg, ← Complex.exp_add]
    congr 1
    convert congrArg (fun r : ℝ => (r : ℂ) * Complex.I) (hreal θ) using 1 <;>
      push_cast <;> ring
  have hfinal := hinterchange.tsum_eq.trans hrhs
  have hmain := hdouble.symm.trans hfinal
  apply mul_left_cancel₀ (show (2 * (Real.pi : ℂ)) ≠ 0 by
    exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
  exact hmain

end LargestTypicalDegrees
