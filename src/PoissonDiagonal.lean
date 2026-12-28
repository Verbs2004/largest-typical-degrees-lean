/-
The diagonal Poisson mass and explicit de-Poissonization.  The antitone
Stirling sequence gives a completely elementary uniform lower bound on the
mass at the mean, with no asymptotic argument.
-/
import PoissonizedMixture

open scoped BigOperators Topology NNReal Nat ENNReal
open Filter MeasureTheory Real ProbabilityTheory

namespace LargestTypicalDegrees.Poissonized

/-- Diagonal Poisson mass at rate `n+1`, bounded below by `1/(e*sqrt(n+1))`. -/
theorem one_div_exp_mul_sqrt_le_poissonWeight_self (n : ℕ) :
    1 / (Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
      poissonWeight (n + 1 : ℝ≥0) (n + 1) := by
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  let A : ℝ := (m / Real.exp 1) ^ (n + 1)
  have hm : 0 < m := by dsimp [m]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hfact : (0 : ℝ) < ((n + 1)! : ℝ) := by positivity
  have hsqrt : 0 < Real.sqrt (2 * m) := Real.sqrt_pos.mpr (by positivity)
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.zero_add] at hanti
  rw [Stirling.stirlingSeq_one] at hanti
  change (((n + 1)! : ℝ) / (Real.sqrt (2 * m) * A)) ≤
    Real.exp 1 / Real.sqrt 2 at hanti
  have hfact_le : ((n + 1)! : ℝ) ≤
      (Real.exp 1 / Real.sqrt 2) * (Real.sqrt (2 * m) * A) :=
    (div_le_iff₀ (mul_pos hsqrt hA)).mp hanti
  have hweight : poissonWeight (n + 1 : ℝ≥0) (n + 1) =
      Real.exp (-m) * m ^ (n + 1) / ((n + 1)! : ℝ) := by
    simp only [poissonWeight, m, Nat.cast_add, Nat.cast_one]
    push_cast
    rfl
  have hAval : A = Real.exp (-m) * m ^ (n + 1) := by
    dsimp [A]
    rw [div_pow, ← Real.exp_nat_mul]
    dsimp [m]
    push_cast
    rw [show ((n : ℝ) + 1) * 1 = (n : ℝ) + 1 by ring, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  rw [hweight, ← hAval]
  apply (le_div_iff₀ hfact).2
  calc
    (1 / (Real.exp 1 * Real.sqrt m)) * ((n + 1)! : ℝ) ≤
        (1 / (Real.exp 1 * Real.sqrt m)) *
          ((Real.exp 1 / Real.sqrt 2) * (Real.sqrt (2 * m) * A)) := by
      apply mul_le_mul_of_nonneg_left hfact_le
      positivity
    _ = A := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) m]
      have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
      field_simp

/-- Explicit de-Poissonization at the diagonal rate. -/
theorem measureReal_conditional_le_exp_mul_sqrt_poissonMixture
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (μ n)] (N : Ω → ℕ)
    (hN : ∀ n, ∀ᵐ ω ∂μ n, N ω = n) (n : ℕ) {s : Set Ω} (hs : MeasurableSet s) :
    (μ (n + 1)).real s ≤
      (Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        (poissonMixture (n + 1 : ℝ≥0) μ).real s := by
  have hr : 0 < poissonWeight (n + 1 : ℝ≥0) (n + 1) :=
    poissonWeight_pos (by positivity) _
  have hcond := measureReal_conditional_le_div_poissonWeight
    (n + 1 : ℝ≥0) μ N hN (n + 1) hs hr
  have hw := one_div_exp_mul_sqrt_le_poissonWeight_self n
  have hdiv : (poissonMixture (n + 1 : ℝ≥0) μ).real s /
        poissonWeight (n + 1 : ℝ≥0) (n + 1) ≤
      (poissonMixture (n + 1 : ℝ≥0) μ).real s /
        (1 / (Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ))) := by
    apply div_le_div_of_nonneg_left (by positivity)
    · positivity
    · exact hw
  calc
    (μ (n + 1)).real s ≤ (poissonMixture (n + 1 : ℝ≥0) μ).real s /
        poissonWeight (n + 1 : ℝ≥0) (n + 1) := hcond
    _ ≤ (poissonMixture (n + 1 : ℝ≥0) μ).real s /
        (1 / (Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ))) := hdiv
    _ = (Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ)) *
        (poissonMixture (n + 1 : ℝ≥0) μ).real s := by
      have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
      have hs : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp

/-- A cubic Poissonized tail bound gives summable conditional tails.  The
square-root loss from conditioning is absorbed by one extra power. -/
theorem summable_conditional_of_cubic_poissonMixture_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (μ n)] (N : Ω → ℕ)
    (hN : ∀ n, ∀ᵐ ω ∂μ n, N ω = n)
    (bad : ℕ → Set Ω) (hbad : ∀ n, MeasurableSet (bad n)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ, (poissonMixture (n + 1 : ℝ≥0) μ).real (bad (n + 1)) ≤
      C / (((n + 2 : ℕ) : ℝ) ^ 3)) :
    Summable fun n => (μ (n + 1)).real (bad (n + 1)) := by
  have hpoint (n : ℕ) : (μ (n + 1)).real (bad (n + 1)) ≤
      (Real.exp 1 * C) / (((n + 2 : ℕ) : ℝ) ^ 2) := by
    calc
      (μ (n + 1)).real (bad (n + 1)) ≤
          (Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            (poissonMixture (n + 1 : ℝ≥0) μ).real (bad (n + 1)) :=
        measureReal_conditional_le_exp_mul_sqrt_poissonMixture μ N hN n (hbad (n + 1))
      _ ≤ (Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          (C / (((n + 2 : ℕ) : ℝ) ^ 3)) := by
        apply mul_le_mul_of_nonneg_left (hbound n)
        positivity
      _ ≤ (Real.exp 1 * C) / (((n + 2 : ℕ) : ℝ) ^ 2) := by
        have hs : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
          have hs' := Real.sqrt_le_sqrt
            (show ((n + 1 : ℕ) : ℝ) ≤ (((n + 2 : ℕ) : ℝ) ^ 2) by
              have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              push_cast
              nlinarith)
          rw [Real.sqrt_sq (by positivity)] at hs'
          exact hs'
        have hm := mul_le_mul_of_nonneg_left hs
          (mul_nonneg (Real.exp_pos 1).le (by positivity : 0 ≤ C / (((n + 2 : ℕ) : ℝ) ^ 3)))
        calc
          (Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ)) *
              (C / (((n + 2 : ℕ) : ℝ) ^ 3)) ≤
              (Real.exp 1 * ((n + 2 : ℕ) : ℝ)) * (C / (((n + 2 : ℕ) : ℝ) ^ 3)) := by
            simpa only [mul_assoc, mul_comm, mul_left_comm] using hm
          _ = (Real.exp 1 * C) / (((n + 2 : ℕ) : ℝ) ^ 2) := by
            field_simp
  have hs : Summable (fun n : ℕ => 1 / (((n + 2 : ℕ) : ℝ) ^ 2)) := by
    apply (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 2).2
    exact (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  have hcomp : Summable (fun n : ℕ => (Real.exp 1 * C) / (((n + 2 : ℕ) : ℝ) ^ 2)) := by
    have hc := hs.mul_left (Real.exp 1 * C)
    apply hc.congr
    intro n
    ring
  exact Summable.of_nonneg_of_le (fun n => by positivity) hpoint hcomp

end LargestTypicalDegrees.Poissonized
