/-
Higher Poisson moments and their mixture versions.  The shifted-power lemma
uses only `w_{n+1}(n+1) = r*w_n`, so no generating-function differentiation is
needed.
-/
import PoissonizedMixture

open scoped BigOperators Topology NNReal Nat ENNReal
open Filter MeasureTheory Real ProbabilityTheory

namespace LargestTypicalDegrees.Poissonized

/-- Upgrade a Poisson-weighted sum of `(n+1)^k` to the next ordinary power
moment. -/
theorem hasSum_poissonWeight_pow_succ_of_add_one (r : ℝ≥0) (k : ℕ) {M : ℝ}
    (h : HasSum (fun n => poissonWeight r n * ((n : ℝ) + 1) ^ k) M) :
    HasSum (fun n => poissonWeight r n * (n : ℝ) ^ (k + 1)) ((r : ℝ) * M) := by
  have hshift : HasSum
      (fun n => poissonWeight r (n + 1) * (((n + 1 : ℕ) : ℝ) ^ (k + 1)))
      ((r : ℝ) * M) := by
    have hm := h.mul_left (r : ℝ)
    apply hm.congr_fun
    intro n
    have hs : poissonWeight r (n + 1) * (((n + 1 : ℕ) : ℝ)) =
        (r : ℝ) * poissonWeight r n := by
      convert poissonWeight_succ_mul r n using 1
      push_cast
      rfl
    calc
      poissonWeight r (n + 1) * (((n + 1 : ℕ) : ℝ) ^ (k + 1)) =
          (poissonWeight r (n + 1) * (((n + 1 : ℕ) : ℝ))) *
            (((n + 1 : ℕ) : ℝ) ^ k) := by rw [pow_succ]; ring
      _ = (r : ℝ) * poissonWeight r n * (((n + 1 : ℕ) : ℝ) ^ k) := by rw [hs]
      _ = (r : ℝ) * (poissonWeight r n * ((n : ℝ) + 1) ^ k) := by
        push_cast
        ring
  have h' := (hasSum_nat_add_iff
    (f := fun n => poissonWeight r n * (n : ℝ) ^ (k + 1))
    (g := (r : ℝ) * M) 1).1 hshift
  simpa using h'

/-- The shifted second-power sum used for the third moment. -/
theorem hasSum_poissonWeight_add_one_sq (r : ℝ≥0) :
    HasSum (fun n => poissonWeight r n * ((n : ℝ) + 1) ^ 2)
      ((r : ℝ) * ((r : ℝ) + 1) + 2 * (r : ℝ) + 1) := by
  have h := (hasSum_poissonWeight_sq r).add
    (((hasSum_poissonWeight_mul r).mul_left 2).add (hasSum_poissonWeight r))
  convert h using 1
  · ext n
    ring
  · ring

/-- The shifted third-power sum used for the fourth moment. -/
theorem hasSum_poissonWeight_add_one_cube (r : ℝ≥0) {M : ℝ}
    (hM : HasSum (fun n => poissonWeight r n * (n : ℝ) ^ 3) M) :
    HasSum (fun n => poissonWeight r n * ((n : ℝ) + 1) ^ 3)
      (M + 3 * ((r : ℝ) * ((r : ℝ) + 1)) + 3 * (r : ℝ) + 1) := by
  have h := hM.add (((hasSum_poissonWeight_sq r).mul_left 3).add
    (((hasSum_poissonWeight_mul r).mul_left 3).add (hasSum_poissonWeight r)))
  convert h using 1
  · ext n
    ring
  · ring

/-- Third Poisson moment as a sum of masses. -/
theorem hasSum_poissonWeight_cube (r : ℝ≥0) :
    HasSum (fun n => poissonWeight r n * (n : ℝ) ^ 3)
      ((r : ℝ) ^ 3 + 3 * (r : ℝ) ^ 2 + (r : ℝ)) := by
  have h := hasSum_poissonWeight_pow_succ_of_add_one r 2
    (hasSum_poissonWeight_add_one_sq r)
  convert h using 1
  ring

/-- Fourth Poisson moment as a sum of masses. -/
theorem hasSum_poissonWeight_pow_four (r : ℝ≥0) :
    HasSum (fun n => poissonWeight r n * (n : ℝ) ^ 4)
      ((r : ℝ) ^ 4 + 6 * (r : ℝ) ^ 3 + 7 * (r : ℝ) ^ 2 + (r : ℝ)) := by
  have h3 := hasSum_poissonWeight_cube r
  have h := hasSum_poissonWeight_pow_succ_of_add_one r 3
    (hasSum_poissonWeight_add_one_cube r h3)
  convert h using 1
  ring

/-- Any evaluated power series gives the corresponding Poisson integral. -/
theorem integral_natCast_pow_of_hasSum (r : ℝ≥0) (k : ℕ) {M : ℝ}
    (h : HasSum (fun n => poissonWeight r n * (n : ℝ) ^ k) M) :
    ∫ n, (n : ℝ) ^ k ∂ProbabilityTheory.poissonMeasure r = M := by
  rw [integral_poissonMeasure]
  simpa only [smul_eq_mul, poissonWeight] using h.tsum_eq

/-- Third moment of the Poisson distribution. -/
theorem integral_natCast_cube_poissonMeasure (r : ℝ≥0) :
    ∫ n, (n : ℝ) ^ 3 ∂ProbabilityTheory.poissonMeasure r =
      (r : ℝ) ^ 3 + 3 * (r : ℝ) ^ 2 + (r : ℝ) :=
  integral_natCast_pow_of_hasSum r 3 (hasSum_poissonWeight_cube r)

/-- Fourth moment of the Poisson distribution. -/
theorem integral_natCast_pow_four_poissonMeasure (r : ℝ≥0) :
    ∫ n, (n : ℝ) ^ 4 ∂ProbabilityTheory.poissonMeasure r =
      (r : ℝ) ^ 4 + 6 * (r : ℝ) ^ 3 + 7 * (r : ℝ) ^ 2 + (r : ℝ) :=
  integral_natCast_pow_of_hasSum r 4 (hasSum_poissonWeight_pow_four r)

lemma integrable_natCast_cube_poissonMeasure (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ) ^ 3) (ProbabilityTheory.poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have h := (hasSum_poissonWeight_cube r).summable
  apply h.congr
  intro n
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg n) 3
  simp only [poissonWeight, Real.norm_eq_abs, abs_of_nonneg hn]

lemma integrable_natCast_pow_four_poissonMeasure (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ) ^ 4) (ProbabilityTheory.poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  have h := (hasSum_poissonWeight_pow_four r).summable
  apply h.congr
  intro n
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg n) 4
  simp only [poissonWeight, Real.norm_eq_abs, abs_of_nonneg hn]

section Mixture

variable {Ω : Type*} [MeasurableSpace Ω]
variable (r : ℝ≥0) (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
variable (N : Ω → ℕ) (hN : ∀ n, ∀ᵐ ω ∂μ n, N ω = n)
include hN

/-- Generic power-moment formula for a Poisson mixture. -/
theorem integral_rank_pow_of_hasSum (k : ℕ) {M : ℝ}
    (h : HasSum (fun n => poissonWeight r n * (n : ℝ) ^ k) M) :
    (∫ ω, (N ω : ℝ) ^ k ∂poissonMixture r μ) = M := by
  have hF : Summable fun n => poissonWeight r n * ‖(n : ℝ) ^ k‖ := by
    apply h.summable.congr
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg n) k
    simp only [Real.norm_eq_abs, abs_of_nonneg hn]
  have hi := integral_comp_rank_poissonMixture r μ N hN (fun n => (n : ℝ) ^ k) hF
  rw [h.tsum_eq] at hi
  exact hi

/-- Third rank moment under a Poisson mixture. -/
theorem integral_rank_cube_poissonMixture :
    (∫ ω, (N ω : ℝ) ^ 3 ∂poissonMixture r μ) =
      (r : ℝ) ^ 3 + 3 * (r : ℝ) ^ 2 + (r : ℝ) :=
  integral_rank_pow_of_hasSum r μ N hN 3 (hasSum_poissonWeight_cube r)

/-- Fourth rank moment under a Poisson mixture. -/
theorem integral_rank_pow_four_poissonMixture :
    (∫ ω, (N ω : ℝ) ^ 4 ∂poissonMixture r μ) =
      (r : ℝ) ^ 4 + 6 * (r : ℝ) ^ 3 + 7 * (r : ℝ) ^ 2 + (r : ℝ) :=
  integral_rank_pow_of_hasSum r μ N hN 4 (hasSum_poissonWeight_pow_four r)

end Mixture

end LargestTypicalDegrees.Poissonized
