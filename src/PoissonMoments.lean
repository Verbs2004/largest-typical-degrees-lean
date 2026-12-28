/-
Moments of the Poisson law, in the normalization used by Poissonized
Plancherel measure.  The installed Poisson API supplies the integral as a
series; these lemmas evaluate the first two series without any determinantal
or representation-theoretic assumptions.
-/
import Mathlib

open scoped BigOperators Topology NNReal Nat
open Filter MeasureTheory Real ProbabilityTheory

namespace LargestTypicalDegrees.Poissonized

/-- The real Poisson mass at `n`, with rate `r`. -/
noncomputable def poissonWeight (r : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n !)

lemma hasSum_poissonWeight (r : ℝ≥0) :
    HasSum (poissonWeight r) 1 := by
  change HasSum (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n !)) 1
  exact hasSum_one_poissonMeasure r

lemma poissonWeight_nonneg (r : ℝ≥0) (n : ℕ) : 0 ≤ poissonWeight r n := by
  unfold poissonWeight
  positivity

lemma poissonWeight_pos {r : ℝ≥0} (hr : 0 < r) (n : ℕ) : 0 < poissonWeight r n := by
  unfold poissonWeight
  positivity

lemma poissonWeight_succ_mul (r : ℝ≥0) (n : ℕ) :
    poissonWeight r (n + 1) * (n + 1 : ℝ) = (r : ℝ) * poissonWeight r n := by
  unfold poissonWeight
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- The first factorial/power series of the Poisson masses sums to the rate. -/
theorem hasSum_poissonWeight_mul (r : ℝ≥0) :
    HasSum (fun n => poissonWeight r n * (n : ℝ)) (r : ℝ) := by
  have hshift : HasSum
      (fun n => poissonWeight r (n + 1) * ((n + 1 : ℕ) : ℝ)) (r : ℝ) := by
    have h := (hasSum_poissonWeight r).mul_left (r : ℝ)
    rw [mul_one] at h
    apply h.congr_fun
    intro n
    push_cast
    exact poissonWeight_succ_mul r n
  have h := (hasSum_nat_add_iff
    (f := fun n => poissonWeight r n * (n : ℝ)) (g := (r : ℝ)) 1).1 hshift
  simpa using h

/-- Mean of the Poisson distribution. -/
theorem integral_natCast_poissonMeasure (r : ℝ≥0) :
    ∫ n, (n : ℝ) ∂ProbabilityTheory.poissonMeasure r = (r : ℝ) := by
  rw [integral_poissonMeasure]
  simpa only [smul_eq_mul, poissonWeight] using
    (hasSum_poissonWeight_mul r).tsum_eq

/-- The weighted series with factor `n + 1`. -/
theorem hasSum_poissonWeight_mul_add_one (r : ℝ≥0) :
    HasSum (fun n => poissonWeight r n * ((n : ℝ) + 1)) ((r : ℝ) + 1) := by
  have h := (hasSum_poissonWeight_mul r).add (hasSum_poissonWeight r)
  convert h using 1
  ext n
  ring

/-- The second power series of the Poisson masses. -/
theorem hasSum_poissonWeight_sq (r : ℝ≥0) :
    HasSum (fun n => poissonWeight r n * (n : ℝ) ^ 2)
      ((r : ℝ) * ((r : ℝ) + 1)) := by
  have hshift : HasSum
      (fun n => poissonWeight r (n + 1) * ((n + 1 : ℕ) : ℝ) ^ 2)
      ((r : ℝ) * ((r : ℝ) + 1)) := by
    have h := (hasSum_poissonWeight_mul_add_one r).mul_left (r : ℝ)
    apply h.congr_fun
    intro n
    have hs : poissonWeight r (n + 1) * (((n + 1 : ℕ) : ℝ)) =
        (r : ℝ) * poissonWeight r n := by
      convert poissonWeight_succ_mul r n using 1
      push_cast
      rfl
    calc
      poissonWeight r (n + 1) * (((n + 1 : ℕ) : ℝ)) ^ 2 =
          (poissonWeight r (n + 1) * (((n + 1 : ℕ) : ℝ))) *
            (((n + 1 : ℕ) : ℝ)) := by ring
      _ = (r : ℝ) * poissonWeight r n * (((n + 1 : ℕ) : ℝ)) := by rw [hs]
      _ = (r : ℝ) * (poissonWeight r n * ((n : ℝ) + 1)) := by
        push_cast
        ring
  have h := (hasSum_nat_add_iff
    (f := fun n => poissonWeight r n * (n : ℝ) ^ 2)
    (g := (r : ℝ) * ((r : ℝ) + 1)) 1).1 hshift
  simpa using h

/-- Second moment of the Poisson distribution. -/
theorem integral_natCast_sq_poissonMeasure (r : ℝ≥0) :
    ∫ n, (n : ℝ) ^ 2 ∂ProbabilityTheory.poissonMeasure r =
      (r : ℝ) ^ 2 + (r : ℝ) := by
  rw [integral_poissonMeasure]
  have h := (hasSum_poissonWeight_sq r).tsum_eq
  calc
    (∑' n : ℕ, Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n !) * (n : ℝ) ^ 2) =
        (r : ℝ) * ((r : ℝ) + 1) := by
      simpa only [smul_eq_mul, poissonWeight] using h
    _ = (r : ℝ) ^ 2 + (r : ℝ) := by ring

lemma integrable_natCast_poissonMeasure (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (ProbabilityTheory.poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have h := (hasSum_poissonWeight_mul r).summable
  apply h.congr
  intro n
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  simp only [poissonWeight, Real.norm_eq_abs, abs_of_nonneg hn]

lemma integrable_natCast_sq_poissonMeasure (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ) ^ 2) (ProbabilityTheory.poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have h := (hasSum_poissonWeight_sq r).summable
  apply h.congr
  intro n
  simp only [poissonWeight, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ))]

lemma memLp_natCast_poissonMeasure (r : ℝ≥0) :
    MemLp (fun n : ℕ => (n : ℝ)) 2 (ProbabilityTheory.poissonMeasure r) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).2
    (integrable_natCast_sq_poissonMeasure r)

/-- Variance of the Poisson distribution. -/
theorem variance_natCast_poissonMeasure (r : ℝ≥0) :
    ProbabilityTheory.variance (fun n : ℕ => (n : ℝ))
      (ProbabilityTheory.poissonMeasure r) = (r : ℝ) := by
  rw [ProbabilityTheory.variance_eq_sub (memLp_natCast_poissonMeasure r)]
  change (∫ n, (n : ℝ) ^ 2 ∂ProbabilityTheory.poissonMeasure r) -
    (∫ n, (n : ℝ) ∂ProbabilityTheory.poissonMeasure r) ^ 2 = (r : ℝ)
  rw [integral_natCast_sq_poissonMeasure, integral_natCast_poissonMeasure]
  ring

end LargestTypicalDegrees.Poissonized
