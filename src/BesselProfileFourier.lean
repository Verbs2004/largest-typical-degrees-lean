/-
Fourier form of the actual cumulative Bessel/arcsine mean-profile identity.
-/
import CosineKernel
import BesselMeanProfileIdentity

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Mean of a real integer weight. -/
noncomputable def integerMean (p : ℤ → ℝ) : ℝ := ∑' x : ℤ, p x * (x : ℝ)

/-- Real cosine and sine coefficients of an integer weight. -/
noncomputable def integerCosChar (p : ℤ → ℝ) (u : ℝ) : ℝ :=
  ∑' x : ℤ, p x * Real.cos (u * (x : ℝ))
noncomputable def integerSinChar (p : ℤ → ℝ) (u : ℝ) : ℝ :=
  ∑' x : ℤ, p x * Real.sin (u * (x : ℝ))

/-- Frequency-kernel part of the absolute-moment Fourier integral. -/
noncomputable def integerCharKernel (p : ℤ → ℝ) (j : ℤ) (u : ℝ) : ℝ :=
  (Real.cos (u * (j : ℝ)) * integerCosChar p u +
    Real.sin (u * (j : ℝ)) * integerSinChar p u) / u ^ 2

lemma summable_mean_weight (p : ℤ → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hpabs : Summable (fun x : ℤ => |(x : ℝ)| * p x)) :
    Summable (fun x : ℤ => p x * (x : ℝ)) := by
  apply Summable.of_norm_bounded hpabs
  intro x
  rw [norm_mul, Real.norm_of_nonneg (hp0 x), Real.norm_eq_abs]
  exact le_of_eq (mul_comm _ _)

lemma summable_abs_sub_weight (p : ℤ → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp : Summable p) (hpabs : Summable (fun x : ℤ => |(x : ℝ)| * p x)) (j : ℤ) :
    Summable (fun x : ℤ => p x * |(x : ℝ) - (j : ℝ)|) := by
  have hmajor : Summable (fun x : ℤ => p x * (|(j : ℝ)| + |(x : ℝ)|)) := by
    have h := (hp.mul_left |(j : ℝ)|).add hpabs
    apply h.congr
    intro x
    ring
  apply Summable.of_norm_bounded hmajor
  intro x
  rw [norm_mul, Real.norm_of_nonneg (hp0 x), Real.norm_eq_abs, abs_abs]
  exact mul_le_mul_of_nonneg_left (abs_sub_comm (x : ℝ) (j : ℝ) ▸ abs_sub _ _) (hp0 x)

lemma summable_cos_weight (p : ℤ → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp : Summable p) (u : ℝ) : Summable (fun x : ℤ => p x * Real.cos (u * (x : ℝ))) := by
  apply Summable.of_norm_bounded hp
  intro x
  rw [norm_mul, Real.norm_of_nonneg (hp0 x)]
  exact mul_le_of_le_one_right (hp0 x) (Real.abs_cos_le_one _)

lemma summable_sin_weight (p : ℤ → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp : Summable p) (u : ℝ) : Summable (fun x : ℤ => p x * Real.sin (u * (x : ℝ))) := by
  apply Summable.of_norm_bounded hp
  intro x
  rw [norm_mul, Real.norm_of_nonneg (hp0 x)]
  exact mul_le_of_le_one_right (hp0 x) (Real.abs_sin_le_one _)

/-- Positive-part moment at an integer cutoff in terms of the absolute moment
and mean. -/
theorem integerPositivePartMoment_eq_half (p : ℤ → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp : Summable p)
    (hpabs : Summable (fun x : ℤ => |(x : ℝ)| * p x))
    (hpsum : (∑' x, p x) = 1) (j : ℤ) :
    integerPositivePartMoment p j =
      (integerAbsMoment p j + (j : ℝ) - integerMean p) / 2 := by
  have hmean := summable_mean_weight p hp0 hpabs
  have habs := summable_abs_sub_weight p hp0 hp hpabs j
  have hlin : Summable (fun x : ℤ => p x * ((j : ℝ) - (x : ℝ))) := by
    have h := (hp.mul_left (j : ℝ)).sub hmean
    apply h.congr
    intro x
    ring
  have hlinval : (∑' x : ℤ, p x * ((j : ℝ) - (x : ℝ))) =
      (j : ℝ) - integerMean p := by
    have h := (hp.mul_left (j : ℝ)).tsum_sub hmean
    calc
      (∑' x : ℤ, p x * ((j : ℝ) - (x : ℝ))) =
          ∑' x : ℤ, ((j : ℝ) * p x - p x * (x : ℝ)) := by
        apply tsum_congr
        intro x
        ring
      _ = (∑' x : ℤ, (j : ℝ) * p x) - integerMean p := h
      _ = (j : ℝ) - integerMean p := by
        dsimp [integerMean]
        rw [tsum_mul_left, hpsum]
        ring
  unfold integerPositivePartMoment integerAbsMoment
  calc
    (∑' x : ℤ, p x * max ((j : ℝ) - (x : ℝ)) 0) =
        ∑' x : ℤ, ((1 / 2 : ℝ) * (p x * |(x : ℝ) - (j : ℝ)|) +
          (1 / 2 : ℝ) * (p x * ((j : ℝ) - (x : ℝ)))) := by
      apply tsum_congr
      intro x
      by_cases hx : 0 ≤ (j : ℝ) - (x : ℝ)
      · have hxi : (x : ℝ) - (j : ℝ) ≤ 0 := by linarith
        rw [max_eq_left hx, abs_of_nonpos hxi]
        ring
      · have hx' : (j : ℝ) - (x : ℝ) < 0 := lt_of_not_ge hx
        have hxi : 0 ≤ (x : ℝ) - (j : ℝ) := by linarith
        rw [max_eq_right (le_of_not_ge hx), abs_of_nonneg hxi]
        ring
    _ = (1 / 2 : ℝ) * (∑' x : ℤ, p x * |(x : ℝ) - (j : ℝ)|) +
          (1 / 2 : ℝ) * (∑' x : ℤ, p x * ((j : ℝ) - (x : ℝ))) := by
      rw [(habs.mul_left (1 / 2 : ℝ)).tsum_add (hlin.mul_left (1 / 2 : ℝ)),
        tsum_mul_left, tsum_mul_left]
    _ = ((∑' x : ℤ, p x * |(x : ℝ) - (j : ℝ)|) + (j : ℝ) - integerMean p) / 2 := by
      rw [hlinval]
      ring

/-- The integer cosine-kernel moment splits off its characteristic part. -/
theorem integerCosineKernelMoment_eq_sub_charKernel
    (p : ℤ → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp : Summable p)
    (hpsum : (∑' x, p x) = 1) (j : ℤ) (u : ℝ) :
    integerCosineKernelMoment p j u = 1 / u ^ 2 - integerCharKernel p j u := by
  have hc := summable_cos_weight p hp0 hp u
  have hs := summable_sin_weight p hp0 hp u
  have hchar : (∑' x : ℤ, p x *
      (Real.cos (u * (j : ℝ)) * Real.cos (u * (x : ℝ)) +
        Real.sin (u * (j : ℝ)) * Real.sin (u * (x : ℝ))) / u ^ 2) =
      integerCharKernel p j u := by
    have hrewrite : (fun x : ℤ => p x *
        (Real.cos (u * (j : ℝ)) * Real.cos (u * (x : ℝ)) +
          Real.sin (u * (j : ℝ)) * Real.sin (u * (x : ℝ))) / u ^ 2) =
        (fun x : ℤ => Real.cos (u * (j : ℝ)) * (p x * Real.cos (u * (x : ℝ))) / u ^ 2 +
          Real.sin (u * (j : ℝ)) * (p x * Real.sin (u * (x : ℝ))) / u ^ 2) := by
      funext x
      ring
    rw [hrewrite]
    have hc' : Summable (fun x : ℤ =>
        Real.cos (u * (j : ℝ)) * (p x * Real.cos (u * (x : ℝ))) / u ^ 2) :=
      (hc.mul_left (Real.cos (u * (j : ℝ)))).div_const (u ^ 2)
    have hs' : Summable (fun x : ℤ =>
        Real.sin (u * (j : ℝ)) * (p x * Real.sin (u * (x : ℝ))) / u ^ 2) :=
      (hs.mul_left (Real.sin (u * (j : ℝ)))).div_const (u ^ 2)
    rw [hc'.tsum_add hs']
    dsimp [integerCharKernel, integerCosChar, integerSinChar]
    simp_rw [div_eq_mul_inv, mul_assoc]
    rw [tsum_mul_left, tsum_mul_left]
    simp_rw [← mul_assoc, tsum_mul_right]
    ring
  unfold integerCosineKernelMoment
  calc
    (∑' x : ℤ, p x * cosKernel ((x : ℝ) - (j : ℝ)) u) =
        ∑' x : ℤ, (p x / u ^ 2 - p x *
          (Real.cos (u * (j : ℝ)) * Real.cos (u * (x : ℝ)) +
            Real.sin (u * (j : ℝ)) * Real.sin (u * (x : ℝ))) / u ^ 2) := by
      apply tsum_congr
      intro x
      dsimp [cosKernel]
      rw [show u * ((x : ℝ) - (j : ℝ)) = u * (x : ℝ) - u * (j : ℝ) by ring,
        Real.cos_sub]
      ring
    _ = (∑' x : ℤ, p x / u ^ 2) - ∑' x : ℤ, p x *
          (Real.cos (u * (j : ℝ)) * Real.cos (u * (x : ℝ)) +
            Real.sin (u * (j : ℝ)) * Real.sin (u * (x : ℝ))) / u ^ 2 := by
      have hsecond : Summable (fun x : ℤ => p x *
          (Real.cos (u * (j : ℝ)) * Real.cos (u * (x : ℝ)) +
            Real.sin (u * (j : ℝ)) * Real.sin (u * (x : ℝ))) / u ^ 2) := by
        have hc' : Summable (fun x : ℤ =>
            Real.cos (u * (j : ℝ)) * (p x * Real.cos (u * (x : ℝ))) / u ^ 2) :=
          (hc.mul_left (Real.cos (u * (j : ℝ)))).div_const (u ^ 2)
        have hs' : Summable (fun x : ℤ =>
            Real.sin (u * (j : ℝ)) * (p x * Real.sin (u * (x : ℝ))) / u ^ 2) :=
          (hs.mul_left (Real.sin (u * (j : ℝ)))).div_const (u ^ 2)
        have hsum := hc'.add hs'
        apply hsum.congr
        intro x
        ring
      exact (hp.div_const (u ^ 2)).tsum_sub hsecond
    _ = 1 / u ^ 2 - integerCharKernel p j u := by
      rw [hchar]
      simp_rw [div_eq_mul_inv]
      rw [tsum_mul_right, hpsum]

/-- Cosine and sine coefficients of the squared-Bessel law. -/
noncomputable def besselCosChar (t u : ℝ) : ℝ := integerCosChar (besselSquareWeight t) u
noncomputable def besselSinChar (t u : ℝ) : ℝ := integerSinChar (besselSquareWeight t) u

lemma summable_besselSquareFourier (t u : ℝ) :
    Summable (fun r : ℤ => (besselJZ r (2 * t) : ℂ) ^ 2 *
      Complex.exp ((r : ℂ) * (u : ℂ) * Complex.I)) := by
  apply Summable.of_norm_bounded (summable_besselJZ_sq (2 * t))
  intro r
  rw [norm_mul, norm_exp_int_mul_ofReal_mul_I, mul_one, ← Complex.ofReal_pow,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

/-- Real part of the squared-Bessel characteristic function. -/
theorem besselCosChar_eq (t u : ℝ) :
    besselCosChar t u = besselJ 0 (PoissonMean.poissonArgument t u) := by
  have hre : (besselJ 0 (PoissonMean.poissonArgument t u) : ℂ).re =
      ∑' r : ℤ, (((besselJZ r (2 * t) : ℂ) ^ 2 *
        Complex.exp ((r : ℂ) * (u : ℂ) * Complex.I)).re) := by
    rw [← tsum_besselJZ_sq_mul_exp]
    exact Complex.reCLM.map_tsum (summable_besselSquareFourier t u)
  calc
    besselCosChar t u = ∑' r : ℤ, (((besselJZ r (2 * t) : ℂ) ^ 2 *
        Complex.exp ((r : ℂ) * (u : ℂ) * Complex.I)).re) := by
      unfold besselCosChar integerCosChar besselSquareWeight
      apply tsum_congr
      intro r
      rw [show (r : ℂ) * (u : ℂ) * Complex.I = (((r : ℝ) * u : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I]
      simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.add_re,
        Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero]
      push_cast
      ring
    _ = (besselJ 0 (PoissonMean.poissonArgument t u) : ℂ).re := hre.symm
    _ = besselJ 0 (PoissonMean.poissonArgument t u) := by simp

/-- Imaginary part of the squared-Bessel characteristic function vanishes. -/
theorem besselSinChar_eq_zero (t u : ℝ) : besselSinChar t u = 0 := by
  have him : (besselJ 0 (PoissonMean.poissonArgument t u) : ℂ).im =
      ∑' r : ℤ, (((besselJZ r (2 * t) : ℂ) ^ 2 *
        Complex.exp ((r : ℂ) * (u : ℂ) * Complex.I)).im) := by
    rw [← tsum_besselJZ_sq_mul_exp]
    exact Complex.imCLM.map_tsum (summable_besselSquareFourier t u)
  calc
    besselSinChar t u = ∑' r : ℤ, (((besselJZ r (2 * t) : ℂ) ^ 2 *
        Complex.exp ((r : ℂ) * (u : ℂ) * Complex.I)).im) := by
      unfold besselSinChar integerSinChar besselSquareWeight
      apply tsum_congr
      intro r
      rw [show (r : ℂ) * (u : ℂ) * Complex.I = (((r : ℝ) * u : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I]
      simp only [← Complex.ofReal_pow, Complex.mul_im, Complex.add_im,
        Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, zero_add]
      push_cast
      ring
    _ = (besselJ 0 (PoissonMean.poissonArgument t u) : ℂ).im := him.symm
    _ = 0 := by simp

/-- Finite-expectation scalar multiplication. -/
lemma expect_const_mul_left (L : BoundedLaw) (c : ℝ) (f : ℤ → ℝ) :
    expect L (fun z => c * f z) = c * expect L f := by
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  ring

/-- Randomized rounding at an integer threshold preserves absolute value. -/
theorem expect_roundLaw_abs_sub (x : ℝ) (j : ℤ) :
    expect (roundLaw x) (fun z => |(z : ℝ) - (j : ℝ)|) = |x - (j : ℝ)| := by
  have hpoint (z : ℤ) : |(z : ℝ) - (j : ℝ)| =
      2 * max ((z : ℝ) - (j : ℝ)) 0 - ((z : ℝ) - (j : ℝ)) := by
    by_cases hz : 0 ≤ (z : ℝ) - (j : ℝ)
    · rw [abs_of_nonneg hz, max_eq_left hz]
      ring
    · have hz' : (z : ℝ) - (j : ℝ) < 0 := lt_of_not_ge hz
      rw [abs_of_neg hz', max_eq_right (le_of_not_ge hz)]
      ring
  simp_rw [hpoint]
  rw [expect_sub, expect_const_mul_left, expect_roundLaw_posPart_sub]
  have hsub : expect (roundLaw x) (fun z => (z : ℝ)) - (j : ℝ) =
      expect (roundLaw x) (fun z => (z : ℝ) - (j : ℝ)) :=
    expect_sub_const (roundLaw x) (fun z => (z : ℝ)) (j : ℝ)
  rw [← hsub, expect_roundLaw_id]
  by_cases hx : 0 ≤ x - (j : ℝ)
  · rw [abs_of_nonneg hx, max_eq_left hx]
    ring
  · have hx' : x - (j : ℝ) < 0 := lt_of_not_ge hx
    rw [abs_of_neg hx', max_eq_right (le_of_not_ge hx)]
    ring

lemma integerMean_mass (L : BoundedLaw) : integerMean L.mass = expect L (fun z => (z : ℝ)) := by
  unfold integerMean expect
  rw [tsum_eq_sum (f := fun z : ℤ => L.mass z * (z : ℝ))
    (s := lawBox L.radius) (fun z hz => by
      rw [L.mass_eq_zero z (by simpa [lawBox] using hz), zero_mul])]

lemma integerAbsMoment_mass (L : BoundedLaw) (j : ℤ) :
    integerAbsMoment L.mass j = expect L (fun z => |(z : ℝ) - (j : ℝ)|) := by
  unfold integerAbsMoment expect
  rw [tsum_eq_sum (f := fun z : ℤ => L.mass z * |(z : ℝ) - (j : ℝ)|)
    (s := lawBox L.radius) (fun z hz => by
      rw [L.mass_eq_zero z (by simpa [lawBox] using hz), zero_mul])]

/-- The arcsine-rounded absolute moment is the continuous cosine absolute
moment, with no rounding error at integer thresholds. -/
theorem integerAbsMoment_arcsineReferenceWeight (t : ℝ) (j : ℤ) :
    integerAbsMoment (arcsineReferenceWeight t) j =
      angleAverage (fun a => |2 * t * Real.cos a - (j : ℝ)|) := by
  unfold arcsineReferenceWeight
  rw [integerAbsMoment_mass, expect_arcsineRoundedLaw]
  apply congrArg angleAverage
  funext a
  exact expect_roundLaw_abs_sub _ _

lemma integerMean_besselSquareWeight (t : ℝ) : integerMean (besselSquareWeight t) = 0 := by
  unfold integerMean besselSquareWeight
  convert tsum_intCast_mul_besselJZ_sq (2 * t) using 1
  apply tsum_congr
  intro r
  ring

lemma integerMean_arcsineReferenceWeight (t : ℝ) :
    integerMean (arcsineReferenceWeight t) = 0 := by
  unfold arcsineReferenceWeight
  rw [integerMean_mass]
  exact expect_id_eq_zero _ (symmetric_arcsineRoundedLaw t)

/-- Cosine and sine characteristics of the continuous reference cosine. -/
noncomputable def referenceCosChar (t u : ℝ) : ℝ :=
  angleAverage (fun a => Real.cos (u * (2 * t * Real.cos a)))
noncomputable def referenceSinChar (t u : ℝ) : ℝ :=
  angleAverage (fun a => Real.sin (u * (2 * t * Real.cos a)))
noncomputable def referenceCharKernel (t : ℝ) (j : ℤ) (u : ℝ) : ℝ :=
  (Real.cos (u * (j : ℝ)) * referenceCosChar t u +
    Real.sin (u * (j : ℝ)) * referenceSinChar t u) / u ^ 2
noncomputable def referenceCosineKernelMoment (t : ℝ) (j : ℤ) (u : ℝ) : ℝ :=
  angleAverage (fun a => cosKernel (2 * t * Real.cos a - (j : ℝ)) u)

lemma integral_cos_cosine_full (a : ℝ) :
    (∫ θ in 0..2 * Real.pi, Real.cos (a * Real.cos θ)) =
      2 * Real.pi * besselJ 0 a := by
  have h := congrArg Complex.re (integral_exp_cos_eq_two_pi_besselJ_zero a 0)
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at h
  have hfi : IntegrableOn (fun θ : ℝ =>
      Complex.exp (((a * Real.cos (θ - 0) : ℝ) : ℂ) * Complex.I))
      (Set.Ioc 0 (2 * Real.pi)) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact (by fun_prop : Continuous (fun θ : ℝ =>
      Complex.exp (((a * Real.cos (θ - 0) : ℝ) : ℂ) * Complex.I))).intervalIntegrable _ _
  have hre := integral_re hfi
  change (∫ θ in Set.Ioc 0 (2 * Real.pi),
      (Complex.exp (((a * Real.cos (θ - 0) : ℝ) : ℂ) * Complex.I)).re) =
    (∫ θ in Set.Ioc 0 (2 * Real.pi),
      Complex.exp (((a * Real.cos (θ - 0) : ℝ) : ℂ) * Complex.I)).re at hre
  rw [← hre] at h
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at h
  have hfun : (fun θ : ℝ =>
      (Complex.exp (((a * Real.cos (θ - 0) : ℝ) : ℂ) * Complex.I)).re) =
      (fun θ => Real.cos (a * Real.cos θ)) := by
    funext θ
    rw [Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_add, mul_one, add_zero]
  rw [hfun] at h
  simpa using h

/-- The continuous reference cosine has the required zero-order Bessel
characteristic function. -/
theorem referenceCosChar_eq (t u : ℝ) : referenceCosChar t u = besselJ 0 (2 * t * u) := by
  have hfull := integral_cos_cosine_full (2 * t * u)
  have hcont : Continuous (fun θ : ℝ => Real.cos ((2 * t * u) * Real.cos θ)) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
    (hcont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have hsecond : (∫ θ in Real.pi..2 * Real.pi, Real.cos ((2 * t * u) * Real.cos θ)) =
      ∫ θ in 0..Real.pi, Real.cos ((2 * t * u) * Real.cos θ) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ => Real.cos ((2 * t * u) * Real.cos θ)) (2 * Real.pi)
      (a := 0) (b := Real.pi)
    calc
      (∫ θ in Real.pi..2 * Real.pi, Real.cos ((2 * t * u) * Real.cos θ)) =
          ∫ θ in 0..Real.pi, Real.cos ((2 * t * u) * Real.cos (2 * Real.pi - θ)) := by
        simpa only [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] using hcomp.symm
      _ = ∫ θ in 0..Real.pi, Real.cos ((2 * t * u) * Real.cos θ) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        change Real.cos ((2 * t * u) * Real.cos (2 * Real.pi - θ)) =
          Real.cos ((2 * t * u) * Real.cos θ)
        rw [Real.cos_two_pi_sub]
  rw [← hsplit, hsecond] at hfull
  unfold referenceCosChar angleAverage
  have hpi : 0 < Real.pi := Real.pi_pos
  field_simp [hpi.ne']
  ring_nf at hfull ⊢
  linarith

/-- Reflection makes the reference sine characteristic vanish. -/
theorem referenceSinChar_eq_zero (t u : ℝ) : referenceSinChar t u = 0 := by
  let S : ℝ → ℝ := fun a => Real.sin (u * (2 * t * Real.cos a))
  have hcomp := intervalIntegral.integral_comp_sub_left S Real.pi (a := 0) (b := Real.pi)
  have hneg : (∫ a in 0..Real.pi, S a) = -(∫ a in 0..Real.pi, S a) := by
    calc
      (∫ a in 0..Real.pi, S a) = ∫ a in 0..Real.pi, S (Real.pi - a) := by
        simpa using hcomp.symm
      _ = -(∫ a in 0..Real.pi, S a) := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        intro a ha
        dsimp [S]
        rw [Real.cos_pi_sub, show 2 * t * -Real.cos a = -(2 * t * Real.cos a) by ring,
          mul_neg, Real.sin_neg]
  have hzero : (∫ a in 0..Real.pi, S a) = 0 := by linarith
  unfold referenceSinChar angleAverage
  change (1 / Real.pi) * (∫ a in 0..Real.pi, S a) = 0
  rw [hzero]
  ring

/-- The reference cosine-kernel moment splits off its characteristic part. -/
theorem referenceCosineKernelMoment_eq_sub_charKernel (t : ℝ) (j : ℤ) (u : ℝ) :
    referenceCosineKernelMoment t j u = 1 / u ^ 2 - referenceCharKernel t j u := by
  have hpoint (a : ℝ) : cosKernel (2 * t * Real.cos a - (j : ℝ)) u =
      1 / u ^ 2 - (Real.cos (u * (j : ℝ)) * Real.cos (u * (2 * t * Real.cos a)) +
        Real.sin (u * (j : ℝ)) * Real.sin (u * (2 * t * Real.cos a))) * (u ^ 2)⁻¹ := by
    dsimp [cosKernel]
    rw [show u * (2 * t * Real.cos a - (j : ℝ)) =
      u * (2 * t * Real.cos a) - u * (j : ℝ) by ring, Real.cos_sub]
    ring
  have htrig : Continuous (fun a : ℝ =>
      Real.cos (u * (j : ℝ)) * Real.cos (u * (2 * t * Real.cos a)) +
        Real.sin (u * (j : ℝ)) * Real.sin (u * (2 * t * Real.cos a))) := by fun_prop
  have hsecond : IntervalIntegrable (fun a : ℝ =>
      (Real.cos (u * (j : ℝ)) * Real.cos (u * (2 * t * Real.cos a)) +
        Real.sin (u * (j : ℝ)) * Real.sin (u * (2 * t * Real.cos a))) * (u ^ 2)⁻¹)
      volume 0 Real.pi := by
    exact (by fun_prop : Continuous (fun a : ℝ =>
      (Real.cos (u * (j : ℝ)) * Real.cos (u * (2 * t * Real.cos a)) +
        Real.sin (u * (j : ℝ)) * Real.sin (u * (2 * t * Real.cos a))) * (u ^ 2)⁻¹)).intervalIntegrable _ _
  have hcos : IntervalIntegrable (fun a : ℝ =>
      Real.cos (u * (j : ℝ)) * Real.cos (u * (2 * t * Real.cos a))) volume 0 Real.pi :=
    (by fun_prop : Continuous (fun a : ℝ =>
      Real.cos (u * (j : ℝ)) * Real.cos (u * (2 * t * Real.cos a)))).intervalIntegrable _ _
  have hsin : IntervalIntegrable (fun a : ℝ =>
      Real.sin (u * (j : ℝ)) * Real.sin (u * (2 * t * Real.cos a))) volume 0 Real.pi :=
    (by fun_prop : Continuous (fun a : ℝ =>
      Real.sin (u * (j : ℝ)) * Real.sin (u * (2 * t * Real.cos a)))).intervalIntegrable _ _
  unfold referenceCosineKernelMoment referenceCharKernel referenceCosChar referenceSinChar angleAverage
  simp_rw [hpoint]
  rw [intervalIntegral.integral_sub intervalIntegrable_const hsecond,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_add hcos hsin,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  field_simp [Real.pi_ne_zero]
  ring

/-- Absolute moment of the continuous reference cosine. -/
noncomputable def referenceAbsMoment (t : ℝ) (j : ℤ) : ℝ :=
  angleAverage (fun a => |2 * t * Real.cos a - (j : ℝ)|)

/-- Product integrability of the reference cosine kernel. -/
lemma integrable_referenceKernel_prod (t : ℝ) (j : ℤ) :
    Integrable (Function.uncurry (fun a u => cosKernel (2 * t * Real.cos a - (j : ℝ)) u))
      ((volume.restrict (Set.Ioc 0 Real.pi)).prod (volume.restrict (Set.Ioi 0))) := by
  let F : ℝ → ℝ → ℝ := fun a u => cosKernel (2 * t * Real.cos a - (j : ℝ)) u
  let μ := volume.restrict (Set.Ioc (0 : ℝ) Real.pi)
  let ν := volume.restrict (Set.Ioi (0 : ℝ))
  have hmeas : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν) := by
    apply Measurable.aestronglyMeasurable
    dsimp [F, cosKernel]
    measurability
  apply (integrable_prod_iff hmeas).2
  constructor
  · filter_upwards [] with a
    dsimp [F, ν]
    exact integrableOn_cosKernel _
  · have hnorm (a : ℝ) : (∫ u, ‖F a u‖ ∂ν) =
        |2 * t * Real.cos a - (j : ℝ)| * (Real.pi / 2) := by
      have hfun : (fun u => ‖F a u‖) = F a := by
        funext u
        exact Real.norm_of_nonneg (cosKernel_nonneg _ _)
      rw [hfun]
      dsimp [F, ν]
      exact integral_cosKernel _
    change Integrable (fun a => ∫ u, ‖F a u‖ ∂ν) μ
    simp_rw [hnorm]
    change IntegrableOn (fun a : ℝ => |2 * t * Real.cos a - (j : ℝ)| * (Real.pi / 2))
      (Set.Ioc 0 Real.pi)
    rw [← integrableOn_Icc_iff_integrableOn_Ioc]
    exact (by fun_prop : Continuous (fun a : ℝ =>
      |2 * t * Real.cos a - (j : ℝ)| * (Real.pi / 2))).integrableOn_Icc

/-- **Reference absolute-moment/cosine-kernel identity.** -/
theorem referenceAbsMoment_eq_two_div_pi_integral_cosineKernel (t : ℝ) (j : ℤ) :
    referenceAbsMoment t j =
      (2 / Real.pi) * ∫ u in Set.Ioi 0, referenceCosineKernelMoment t j u := by
  let F : ℝ → ℝ → ℝ := fun a u => cosKernel (2 * t * Real.cos a - (j : ℝ)) u
  have hJoint := integrable_referenceKernel_prod t j
  have hswap := integral_integral_swap hJoint
  have hleft : (∫ a in Set.Ioc 0 Real.pi, ∫ u in Set.Ioi 0, F a u) =
      (∫ a in Set.Ioc 0 Real.pi, |2 * t * Real.cos a - (j : ℝ)|) * (Real.pi / 2) := by
    have hpoint (a : ℝ) : (∫ u in Set.Ioi 0, F a u) =
        |2 * t * Real.cos a - (j : ℝ)| * (Real.pi / 2) := by
      dsimp [F]
      exact integral_cosKernel _
    calc
      (∫ a in Set.Ioc 0 Real.pi, ∫ u in Set.Ioi 0, F a u) =
          ∫ a in Set.Ioc 0 Real.pi, |2 * t * Real.cos a - (j : ℝ)| * (Real.pi / 2) := by
        apply integral_congr_ae
        filter_upwards [] with a
        exact hpoint a
      _ = (∫ a in Set.Ioc 0 Real.pi, |2 * t * Real.cos a - (j : ℝ)|) * (Real.pi / 2) := by
        rw [MeasureTheory.integral_mul_const]
  have hright : (∫ u in Set.Ioi 0, ∫ a in Set.Ioc 0 Real.pi, F a u) =
      (∫ a in Set.Ioc 0 Real.pi, |2 * t * Real.cos a - (j : ℝ)|) * (Real.pi / 2) :=
    hswap.symm.trans hleft
  dsimp [referenceAbsMoment, referenceCosineKernelMoment, angleAverage, F]
  rw [MeasureTheory.integral_const_mul]
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi)]
  rw [hright]
  field_simp [Real.pi_ne_zero]

/-- Integrability of the reference cosine-kernel moment. -/
theorem integrableOn_referenceCosineKernelMoment (t : ℝ) (j : ℤ) :
    IntegrableOn (referenceCosineKernelMoment t j) (Set.Ioi 0) := by
  let F : ℝ → ℝ → ℝ := fun a u => cosKernel (2 * t * Real.cos a - (j : ℝ)) u
  have hJoint := (integrable_referenceKernel_prod t j).swap
  have hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.Ioc 0 Real.pi)).prod (volume.restrict (Set.Ioi 0))) := by
    apply Measurable.aestronglyMeasurable
    dsimp [F, cosKernel]
    measurability
  have hout := (integrable_prod_iff hmeas.prod_swap).mp hJoint |>.2
  have hnonneg (a u : ℝ) : 0 ≤ F a u := cosKernel_nonneg _ _
  have hnorm (u : ℝ) : (∫ a in Set.Ioc 0 Real.pi, ‖F a u‖) =
      ∫ a in Set.Ioc 0 Real.pi, F a u := by
    apply integral_congr_ae
    filter_upwards [] with a
    exact Real.norm_of_nonneg (hnonneg a u)
  change Integrable (fun u => ∫ a in Set.Ioc 0 Real.pi, ‖F a u‖)
    (volume.restrict (Set.Ioi 0)) at hout
  simp_rw [hnorm] at hout
  have hout' : IntegrableOn (fun u => ∫ a in Set.Ioc 0 Real.pi, F a u) (Set.Ioi 0) := hout
  unfold referenceCosineKernelMoment angleAverage
  exact MeasureTheory.IntegrableOn.congr_fun (hout'.const_mul (1 / Real.pi))
    (fun u hu => by
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi)])
    measurableSet_Ioi

/-- **The actual cumulative mean-profile identity in Fourier form.**  This is
exactly the signed integrand in the paper, with the Bessel and reference
probability laws constructed above. -/
theorem cumulative_besselMeanProfile_sub_arcsineProfile_fourier (t : ℝ) (j : ℤ) :
    (∑' i : ℤ, if i < j then
      besselMeanProfile t i - profile (arcsineRoundedLaw t) i else 0) =
      (1 / Real.pi) * ∫ u in Set.Ioi 0,
        Real.cos (u * (j : ℝ)) *
          (besselJ 0 (PoissonMean.poissonArgument t u) - besselJ 0 (2 * t * u)) / u ^ 2 := by
  let p : ℤ → ℝ := besselSquareWeight t
  let q : ℤ → ℝ := arcsineReferenceWeight t
  have hp0 : ∀ x, 0 ≤ p x := fun x => sq_nonneg (besselJZ x (2 * t))
  have hq0 : ∀ x, 0 ≤ q x := (arcsineRoundedLaw t).mass_nonneg
  have hp : Summable p := summable_besselJZ_sq (2 * t)
  have hq : Summable q := summable_mass (arcsineRoundedLaw t)
  have hpabs : Summable (fun x : ℤ => |(x : ℝ)| * p x) :=
    summable_abs_intCast_mul_besselJZ_sq (2 * t)
  have hqabs : Summable (fun x : ℤ => |(x : ℝ)| * q x) :=
    summable_abs_intCast_mul_mass (arcsineRoundedLaw t)
  have hpsum : (∑' x, p x) = 1 := tsum_besselJZ_sq (2 * t)
  have hqsum : (∑' x, q x) = 1 := tsum_mass (arcsineRoundedLaw t)
  have hPpos := integerPositivePartMoment_eq_half p hp0 hp hpabs hpsum j
  have hQpos := integerPositivePartMoment_eq_half q hq0 hq hqabs hqsum j
  have hmeanP : integerMean p = 0 := integerMean_besselSquareWeight t
  have hmeanQ : integerMean q = 0 := integerMean_arcsineReferenceWeight t
  have hPos : integerPositivePartMoment q j - integerPositivePartMoment p j =
      (integerAbsMoment q j - integerAbsMoment p j) / 2 := by
    rw [hPpos, hQpos, hmeanP, hmeanQ]
    ring
  have hQabs : integerAbsMoment q j = referenceAbsMoment t j :=
    integerAbsMoment_arcsineReferenceWeight t j
  have hPabsF := integerAbsMoment_eq_two_div_pi_integral_cosineKernel
    p hp0 hp hpabs j
  have hQabsF := referenceAbsMoment_eq_two_div_pi_integral_cosineKernel t j
  have hAbs : integerAbsMoment q j - integerAbsMoment p j =
      (2 / Real.pi) * ((∫ u in Set.Ioi 0, referenceCosineKernelMoment t j u) -
        ∫ u in Set.Ioi 0, integerCosineKernelMoment p j u) := by
    rw [hQabs, hQabsF, hPabsF]
    ring
  have hPInt : IntegrableOn (integerCosineKernelMoment p j) (Set.Ioi 0) :=
    integrableOn_integerCosineKernelMoment p hp0 hp hpabs j
  have hQInt : IntegrableOn (referenceCosineKernelMoment t j) (Set.Ioi 0) :=
    integrableOn_referenceCosineKernelMoment t j
  have hpoint (u : ℝ) : referenceCosineKernelMoment t j u - integerCosineKernelMoment p j u =
      Real.cos (u * (j : ℝ)) *
        (besselJ 0 (PoissonMean.poissonArgument t u) - besselJ 0 (2 * t * u)) / u ^ 2 := by
    rw [referenceCosineKernelMoment_eq_sub_charKernel,
      integerCosineKernelMoment_eq_sub_charKernel p hp0 hp hpsum]
    dsimp [integerCharKernel, referenceCharKernel, p, q]
    have hsP : integerSinChar (besselSquareWeight t) u = 0 := besselSinChar_eq_zero t u
    have hsQ : referenceSinChar t u = 0 := referenceSinChar_eq_zero t u
    have hcP : integerCosChar (besselSquareWeight t) u =
        besselJ 0 (PoissonMean.poissonArgument t u) := besselCosChar_eq t u
    have hcQ : referenceCosChar t u = besselJ 0 (2 * t * u) := referenceCosChar_eq t u
    rw [hsP, hsQ, hcP, hcQ]
    ring
  calc
    (∑' i : ℤ, if i < j then
      besselMeanProfile t i - profile (arcsineRoundedLaw t) i else 0) =
        integerPositivePartMoment q j - integerPositivePartMoment p j :=
      cumulative_besselMeanProfile_sub_arcsineProfile t j
    _ = (integerAbsMoment q j - integerAbsMoment p j) / 2 := hPos
    _ = (1 / Real.pi) * ((∫ u in Set.Ioi 0, referenceCosineKernelMoment t j u) -
        ∫ u in Set.Ioi 0, integerCosineKernelMoment p j u) := by
      rw [hAbs]
      ring
    _ = (1 / Real.pi) * ∫ u in Set.Ioi 0,
        (referenceCosineKernelMoment t j u - integerCosineKernelMoment p j u) := by
      rw [MeasureTheory.integral_sub hQInt hPInt]
    _ = (1 / Real.pi) * ∫ u in Set.Ioi 0,
        Real.cos (u * (j : ℝ)) *
          (besselJ 0 (PoissonMean.poissonArgument t u) - besselJ 0 (2 * t * u)) / u ^ 2 := by
      apply congrArg (fun z : ℝ => (1 / Real.pi) * z)
      apply integral_congr_ae
      filter_upwards [] with u
      exact hpoint u

/-- **Uniform cumulative mean-profile bound.**  The signed Fourier integrand
is dominated by the previously integrated nonnegative profile majorant. -/
theorem abs_cumulative_besselMeanProfile_sub_arcsineProfile_le {t : ℝ} (ht : 1 ≤ t) (j : ℤ) :
    |∑' i : ℤ, if i < j then
      besselMeanProfile t i - profile (arcsineRoundedLaw t) i else 0| ≤
        (152 / 3 : ℝ) / Real.pi := by
  let p : ℤ → ℝ := besselSquareWeight t
  have hp0 : ∀ x, 0 ≤ p x := fun x => sq_nonneg (besselJZ x (2 * t))
  have hp : Summable p := summable_besselJZ_sq (2 * t)
  have hpabs : Summable (fun x : ℤ => |(x : ℝ)| * p x) :=
    summable_abs_intCast_mul_besselJZ_sq (2 * t)
  have hPInt : IntegrableOn (integerCosineKernelMoment p j) (Set.Ioi 0) :=
    integrableOn_integerCosineKernelMoment p hp0 hp hpabs j
  have hQInt : IntegrableOn (referenceCosineKernelMoment t j) (Set.Ioi 0) :=
    integrableOn_referenceCosineKernelMoment t j
  have hpoint (u : ℝ) : referenceCosineKernelMoment t j u - integerCosineKernelMoment p j u =
      Real.cos (u * (j : ℝ)) *
        (besselJ 0 (PoissonMean.poissonArgument t u) - besselJ 0 (2 * t * u)) / u ^ 2 := by
    rw [referenceCosineKernelMoment_eq_sub_charKernel,
      integerCosineKernelMoment_eq_sub_charKernel p hp0 hp (tsum_besselJZ_sq (2 * t))]
    dsimp [integerCharKernel, referenceCharKernel, p]
    have hsP : integerSinChar (besselSquareWeight t) u = 0 := besselSinChar_eq_zero t u
    have hsQ : referenceSinChar t u = 0 := referenceSinChar_eq_zero t u
    have hcP : integerCosChar (besselSquareWeight t) u =
        besselJ 0 (PoissonMean.poissonArgument t u) := besselCosChar_eq t u
    have hcQ : referenceCosChar t u = besselJ 0 (2 * t * u) := referenceCosChar_eq t u
    rw [hsP, hsQ, hcP, hcQ]
    ring
  have hSignedInt : IntegrableOn (fun u =>
      Real.cos (u * (j : ℝ)) *
        (besselJ 0 (PoissonMean.poissonArgument t u) - besselJ 0 (2 * t * u)) / u ^ 2)
      (Set.Ioi 0) := by
    apply (hQInt.sub hPInt).congr_fun (fun u hu => ?_)
      measurableSet_Ioi
    exact hpoint u
  have hdom (u : ℝ) :
      ‖Real.cos (u * (j : ℝ)) *
        (besselJ 0 (PoissonMean.poissonArgument t u) - besselJ 0 (2 * t * u)) / u ^ 2‖ ≤
        PoissonMean.profileIntegrand t u := by
    have hnonneg : 0 ≤ PoissonMean.profileIntegrand t u :=
      div_nonneg (norm_nonneg _) (sq_nonneg _)
    calc
      ‖Real.cos (u * (j : ℝ)) *
          (besselJ 0 (PoissonMean.poissonArgument t u) - besselJ 0 (2 * t * u)) / u ^ 2‖ =
          |Real.cos (u * (j : ℝ))| * PoissonMean.profileIntegrand t u := by
        dsimp [PoissonMean.profileIntegrand]
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg u)]
        ring
      _ ≤ 1 * PoissonMean.profileIntegrand t u := by
        exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hnonneg
      _ = PoissonMean.profileIntegrand t u := one_mul _
  have hIntBound : (∫ u in Set.Ioi 0,
      ‖Real.cos (u * (j : ℝ)) *
        (besselJ 0 (PoissonMean.poissonArgument t u) - besselJ 0 (2 * t * u)) / u ^ 2‖) ≤
        152 / 3 := by
    apply (MeasureTheory.integral_mono_ae hSignedInt.norm
      (PoissonMean.integrableOn_profileIntegrand_Ioi ht) ?_).trans
      (PoissonMean.integral_profileIntegrand_Ioi_le ht)
    filter_upwards [] with u
    exact hdom u
  rw [cumulative_besselMeanProfile_sub_arcsineProfile_fourier, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / Real.pi)]
  calc
    (1 / Real.pi) * |∫ u in Set.Ioi 0,
        Real.cos (u * (j : ℝ)) *
          (besselJ 0 (PoissonMean.poissonArgument t u) - besselJ 0 (2 * t * u)) / u ^ 2| ≤
        (1 / Real.pi) * ∫ u in Set.Ioi 0,
          ‖Real.cos (u * (j : ℝ)) *
            (besselJ 0 (PoissonMean.poissonArgument t u) - besselJ 0 (2 * t * u)) / u ^ 2‖ := by
      exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
    _ ≤ (1 / Real.pi) * (152 / 3) := by
      exact mul_le_mul_of_nonneg_left hIntBound (by positivity)
    _ = (152 / 3 : ℝ) / Real.pi := by ring

end LargestTypicalDegrees
