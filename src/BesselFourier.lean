/-
Complex Laurent and Fourier generating functions for the actual integer-order
Bessel series.  Absolute convergence is proved by the same factorial Cauchy
product used for the real normalization.
-/
import BesselBilinear

open scoped BigOperators Topology Nat
open Finset Filter

namespace LargestTypicalDegrees

lemma summable_norm_expTerm_complex (r : ℂ) :
    Summable (fun n : ℕ => ‖r ^ n / (Nat.factorial n : ℂ)‖) := by
  simpa [norm_div, norm_pow, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ Nat.factorial _)] using
    Real.summable_pow_div_factorial ‖r‖

lemma hasSum_expTerm_complex (r : ℂ) :
    HasSum (fun n : ℕ => r ^ n / (Nat.factorial n : ℂ)) (Complex.exp r) := by
  simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp r

lemma natDiffFiber_term_complex_zpow (z : ℤ) (x : ℝ) (u : ℂ) (hu : u ≠ 0) (m : ℕ) :
    (x * u / 2) ^ ((natDiffFiberEquiv z m).1.1) /
        (Nat.factorial (natDiffFiberEquiv z m).1.1 : ℂ) *
      ((-x / (2 * u)) ^ ((natDiffFiberEquiv z m).1.2) /
        (Nat.factorial (natDiffFiberEquiv z m).1.2 : ℂ)) =
      (besselTermZ z x m : ℂ) * u ^ z := by
  cases z with
  | ofNat n =>
      change (x * u / 2) ^ (m + n) / (Nat.factorial (m + n) : ℂ) *
        ((-x / (2 * u)) ^ m / (Nat.factorial m : ℂ)) =
          (besselTerm n x m : ℂ) * u ^ (n : ℤ)
      simp only [besselTerm, Nat.cast_mul, zpow_natCast]
      push_cast
      rw [show -x / (2 * u) = -(x / (2 * u)) by ring]
      rw [neg_pow]
      simp only [div_pow, mul_pow, pow_add]
      field_simp
      ring
  | negSucc n =>
      change (x * u / 2) ^ m / (Nat.factorial m : ℂ) *
        ((-x / (2 * u)) ^ (m + n + 1) / (Nat.factorial (m + n + 1) : ℂ)) = _
      simp only [besselTermZ, besselTerm, Nat.cast_mul, Int.negSucc_eq, zpow_neg]
      push_cast
      rw [show -x / (2 * u) = -(x / (2 * u)) by ring]
      rw [neg_pow]
      simp only [div_pow, mul_pow, pow_add]
      have huPow : u ^ ((n : ℤ) + 1) = u ^ n * u := by
        rw [zpow_add₀ hu, zpow_one, zpow_natCast]
      field_simp
      rw [huPow]
      ring

/-- The complex Laurent generating function of the actual Bessel series. -/
theorem hasSum_besselJZ_complex_zpow (x : ℝ) (u : ℂ) (hu : u ≠ 0) :
    HasSum (fun z : ℤ => (besselJZ z x : ℂ) * u ^ z)
      (Complex.exp ((x : ℂ) / 2 * (u - u⁻¹))) := by
  let F : ℕ × ℕ → ℂ := fun p =>
    (x * u / 2) ^ p.1 / (Nat.factorial p.1 : ℂ) *
      ((-x / (2 * u)) ^ p.2 / (Nat.factorial p.2 : ℂ))
  have hx : Summable (fun n : ℕ => ‖(x * u / 2) ^ n / (Nat.factorial n : ℂ)‖) :=
    summable_norm_expTerm_complex (x * u / 2)
  have hnx : Summable (fun n : ℕ => ‖(-x / (2 * u)) ^ n /
      (Nat.factorial n : ℂ)‖) := summable_norm_expTerm_complex (-x / (2 * u))
  have hsum : Summable F := by
    dsimp only [F]
    exact summable_mul_of_summable_norm (R := ℂ) (ι := ℕ) (ι' := ℕ)
      (f := fun n : ℕ => (x * u / 2) ^ n / (Nat.factorial n : ℂ))
      (g := fun n : ℕ => (-x / (2 * u)) ^ n / (Nat.factorial n : ℂ)) hx hnx
  have hsumexp : Complex.exp (x * u / 2) * Complex.exp (-x / (2 * u)) = ∑' p, F p := by
    calc
      Complex.exp (x * u / 2) * Complex.exp (-x / (2 * u)) =
          (∑' n : ℕ, (x * u / 2) ^ n / (Nat.factorial n : ℂ)) *
            ∑' n : ℕ, (-x / (2 * u)) ^ n / (Nat.factorial n : ℂ) := by
        rw [(hasSum_expTerm_complex (x * u / 2)).tsum_eq,
          (hasSum_expTerm_complex (-x / (2 * u))).tsum_eq]
      _ = ∑' p, F p := tsum_mul_tsum_of_summable_norm (R := ℂ) (ι := ℕ) (ι' := ℕ)
        (f := fun n : ℕ => (x * u / 2) ^ n / (Nat.factorial n : ℂ))
        (g := fun n : ℕ => (-x / (2 * u)) ^ n / (Nat.factorial n : ℂ)) hx hnx
  have hprod : HasSum F (Complex.exp ((x : ℂ) / 2 * (u - u⁻¹))) := by
    have he : Complex.exp (x * u / 2) * Complex.exp (-x / (2 * u)) =
        Complex.exp ((x : ℂ) / 2 * (u - u⁻¹)) := by
      rw [← Complex.exp_add]
      congr 1
      field_simp
      ring
    rw [← he, hsumexp]
    exact hsum.hasSum
  have hfiber := hprod.tsum_fiberwise (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
  have heq : (fun z : ℤ => ∑' (p : {p : ℕ × ℕ //
      (p.1 : ℤ) - (p.2 : ℤ) = z}), F p) =
      (fun z => (besselJZ z x : ℂ) * u ^ z) := by
    funext z
    calc
      (∑' (p : {p : ℕ × ℕ // (p.1 : ℤ) - (p.2 : ℤ) = z}), F p) =
          ∑' m : ℕ, F (natDiffFiberEquiv z m) :=
        (natDiffFiberEquiv z).tsum_eq (fun p => F p.1) |>.symm
      _ = ∑' m : ℕ, (besselTermZ z x m : ℂ) * u ^ z := by
        apply tsum_congr
        intro m
        exact natDiffFiber_term_complex_zpow z x u hu m
      _ = (∑' m : ℕ, (besselTermZ z x m : ℂ)) * u ^ z := tsum_mul_right
      _ = (besselJZ z x : ℂ) * u ^ z := by
        rw [besselJZ_eq_tsum, Complex.ofReal_tsum]
  change HasSum (fun z : ℤ => ∑' (p : {p : ℕ × ℕ //
    (p.1 : ℤ) - (p.2 : ℤ) = z}), F p.1) _ at hfiber
  rw [heq] at hfiber
  exact hfiber

theorem summable_besselJZ_complex_zpow (x : ℝ) (u : ℂ) (hu : u ≠ 0) :
    Summable (fun z : ℤ => (besselJZ z x : ℂ) * u ^ z) :=
  (hasSum_besselJZ_complex_zpow x u hu).summable

/-- Jacobi--Anger Fourier generating function, with the coefficients written
in the standard form `J_n(x) * exp (n θ I)`. -/
theorem hasSum_besselFourier (x θ : ℝ) :
    HasSum (fun z : ℤ => (besselJZ z x : ℂ) *
      Complex.exp ((z : ℂ) * (θ : ℂ) * Complex.I))
      (Complex.exp ((x * Real.sin θ : ℝ) * Complex.I)) := by
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu : u ≠ 0 := Complex.exp_ne_zero _
  have h := hasSum_besselJZ_complex_zpow x u hu
  have hcoeff : (fun z : ℤ => (besselJZ z x : ℂ) * u ^ z) =
      (fun z : ℤ => (besselJZ z x : ℂ) *
        Complex.exp ((z : ℂ) * (θ : ℂ) * Complex.I)) := by
    funext z
    rw [show u ^ z = Complex.exp ((z : ℂ) * ((θ : ℂ) * Complex.I)) by
      exact (Complex.exp_int_mul ((θ : ℂ) * Complex.I) z).symm]
    ring
  rw [hcoeff] at h
  have harg : (x : ℂ) / 2 * (u - u⁻¹) = (x * Real.sin θ : ℝ) * Complex.I := by
    have hinv : u⁻¹ = Complex.exp (-((θ : ℂ) * Complex.I)) := by
      rw [Complex.exp_neg]
    rw [hinv]
    rw [show u = Complex.cos θ + Complex.sin θ * Complex.I by
      exact Complex.exp_mul_I (θ : ℂ)]
    rw [show Complex.exp (-((θ : ℂ) * Complex.I)) =
        Complex.cos θ - Complex.sin θ * Complex.I by
      rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast
      ring]
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cos]
    push_cast
    ring
  rw [harg] at h
  exact h

theorem summable_besselFourier (x θ : ℝ) :
    Summable (fun z : ℤ => (besselJZ z x : ℂ) *
      Complex.exp ((z : ℂ) * (θ : ℂ) * Complex.I)) :=
  (hasSum_besselFourier x θ).summable

@[simp] theorem tsum_besselFourier (x θ : ℝ) :
    (∑' z : ℤ, (besselJZ z x : ℂ) *
      Complex.exp ((z : ℂ) * (θ : ℂ) * Complex.I)) =
      Complex.exp ((x * Real.sin θ : ℝ) * Complex.I) :=
  (hasSum_besselFourier x θ).tsum_eq

end LargestTypicalDegrees
