/-
Exact second moment of the squared-Bessel distribution.

The three-term recurrence expresses `4*k^2*J_k^2` using shifted products.
The accepted bilateral Gram identities evaluate all the resulting sums, so no
termwise differentiation or additional moment assumption is needed.
-/
import BesselCharacteristic

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- The squared Bessel coefficients have finite second moment. -/
theorem summable_intCast_sq_mul_besselJZ_sq (x : ℝ) :
    Summable (fun k : ℤ => (k : ℝ) ^ 2 * besselJZ k x ^ 2) := by
  let P : ℤ → ℝ := fun k => besselJZ (k - 1) x ^ 2
  let Q : ℤ → ℝ := fun k =>
    2 * (besselJZ (k - 1) x * besselJZ (k + 1) x)
  let R : ℤ → ℝ := fun k => besselJZ (k + 1) x ^ 2
  let A : ℤ → ℝ := fun k => (besselJZ (k - 1) x + besselJZ (k + 1) x) ^ 2
  have hP : Summable P := by
    simpa only [P, pow_two, sub_eq_add_neg, add_zero] using
      summable_besselJZ_mul_add_add (-1) (-1) x
  have hcross : Summable (fun k : ℤ => besselJZ (k - 1) x * besselJZ (k + 1) x) := by
    simpa only [sub_eq_add_neg] using summable_besselJZ_mul_add_add (-1) 1 x
  have hQ : Summable Q := hcross.mul_left 2
  have hR : Summable R := by
    simpa only [R, pow_two] using summable_besselJZ_mul_add_add 1 1 x
  have hAeq : A = fun k => P k + Q k + R k := by
    funext k
    dsimp [A, P, Q, R]
    ring
  have hA : Summable A := by
    rw [hAeq]
    exact (hP.add hQ).add hR
  have hpoint (k : ℤ) :
      4 * ((k : ℝ) ^ 2 * besselJZ k x ^ 2) = x ^ 2 * A k := by
    have hrec := besselJZ_threeTermRecurrence x k
    dsimp [A]
    calc
      4 * ((k : ℝ) ^ 2 * besselJZ k x ^ 2) =
          (2 * (k : ℝ) * besselJZ k x) ^ 2 := by ring
      _ = (x * (besselJZ (k - 1) x + besselJZ (k + 1) x)) ^ 2 := by rw [hrec]
      _ = x ^ 2 * (besselJZ (k - 1) x + besselJZ (k + 1) x) ^ 2 := by ring
  have hscaled : Summable (fun k : ℤ => x ^ 2 * A k) := hA.mul_left _
  have hfour : Summable (fun k : ℤ =>
      4 * ((k : ℝ) ^ 2 * besselJZ k x ^ 2)) := by
    apply hscaled.congr
    intro k
    exact (hpoint k).symm
  have h := hfour.mul_left (1 / 4 : ℝ)
  apply h.congr
  intro k
  ring

/-- **Exact second moment.**  In the paper's normalization `x = 2*t`, this is
`∑ᵣ r² Jᵣ(2t)² = 2*t²`. -/
theorem tsum_intCast_sq_mul_besselJZ_sq (x : ℝ) :
    (∑' k : ℤ, (k : ℝ) ^ 2 * besselJZ k x ^ 2) = x ^ 2 / 2 := by
  let P : ℤ → ℝ := fun k => besselJZ (k - 1) x ^ 2
  let Q : ℤ → ℝ := fun k =>
    2 * (besselJZ (k - 1) x * besselJZ (k + 1) x)
  let R : ℤ → ℝ := fun k => besselJZ (k + 1) x ^ 2
  let A : ℤ → ℝ := fun k => (besselJZ (k - 1) x + besselJZ (k + 1) x) ^ 2
  have hP : Summable P := by
    simpa only [P, pow_two, sub_eq_add_neg, add_zero] using
      summable_besselJZ_mul_add_add (-1) (-1) x
  have hcross : Summable (fun k : ℤ => besselJZ (k - 1) x * besselJZ (k + 1) x) := by
    simpa only [sub_eq_add_neg] using summable_besselJZ_mul_add_add (-1) 1 x
  have hQ : Summable Q := hcross.mul_left 2
  have hR : Summable R := by
    simpa only [R, pow_two] using summable_besselJZ_mul_add_add 1 1 x
  have hAeq : A = fun k => P k + Q k + R k := by
    funext k
    dsimp [A, P, Q, R]
    ring
  have hA : Summable A := by
    rw [hAeq]
    exact (hP.add hQ).add hR
  have hPt : (∑' k, P k) = 1 := by
    have h := tsum_besselGram_shift (-1) 0 x
    rw [besselGram_zero] at h
    simpa only [P, pow_two, sub_eq_add_neg, add_zero] using h
  have hQt : (∑' k, Q k) = 0 := by
    have h := tsum_besselGram_shift (-1) 2 x
    rw [besselGram_eq_zero_of_ne_zero (by norm_num : (2 : ℤ) ≠ 0)] at h
    have hc : (∑' k : ℤ, besselJZ (k - 1) x * besselJZ (k + 1) x) = 0 := by
      calc
        (∑' k : ℤ, besselJZ (k - 1) x * besselJZ (k + 1) x) =
            ∑' k : ℤ, besselJZ (k + -1) x * besselJZ (k + -1 + 2) x := by
          apply tsum_congr
          intro k
          congr 2 <;> ring
        _ = 0 := h
    dsimp [Q]
    rw [tsum_mul_left, hc, mul_zero]
  have hRt : (∑' k, R k) = 1 := by
    have h := tsum_besselGram_shift 1 0 x
    rw [besselGram_zero] at h
    simpa only [R, pow_two, add_zero] using h
  have hAt : (∑' k, A k) = 2 := by
    rw [hAeq, (hP.add hQ).tsum_add hR, hP.tsum_add hQ, hPt, hQt, hRt]
    ring
  have hpoint (k : ℤ) :
      4 * ((k : ℝ) ^ 2 * besselJZ k x ^ 2) = x ^ 2 * A k := by
    have hrec := besselJZ_threeTermRecurrence x k
    dsimp [A]
    calc
      4 * ((k : ℝ) ^ 2 * besselJZ k x ^ 2) =
          (2 * (k : ℝ) * besselJZ k x) ^ 2 := by ring
      _ = (x * (besselJZ (k - 1) x + besselJZ (k + 1) x)) ^ 2 := by rw [hrec]
      _ = x ^ 2 * (besselJZ (k - 1) x + besselJZ (k + 1) x) ^ 2 := by ring
  have hfinal : 4 * (∑' k : ℤ, (k : ℝ) ^ 2 * besselJZ k x ^ 2) = 2 * x ^ 2 := by
    rw [← tsum_mul_left]
    calc
      (∑' k : ℤ, 4 * ((k : ℝ) ^ 2 * besselJZ k x ^ 2)) =
          ∑' k : ℤ, x ^ 2 * A k := tsum_congr hpoint
      _ = x ^ 2 * ∑' k, A k := tsum_mul_left
      _ = 2 * x ^ 2 := by rw [hAt]; ring
  linarith

/-- Paper-variable form of the exact second moment. -/
theorem tsum_intCast_sq_mul_besselJZ_two_mul_sq (t : ℝ) :
    (∑' k : ℤ, (k : ℝ) ^ 2 * besselJZ k (2 * t) ^ 2) = 2 * t ^ 2 := by
  rw [tsum_intCast_sq_mul_besselJZ_sq]
  ring

/-- Squared Bessel coefficients are invariant under reflection of the order. -/
lemma besselJZ_sq_neg (k : ℤ) (x : ℝ) :
    besselJZ (-k) x ^ 2 = besselJZ k x ^ 2 := by
  have h := norm_besselJZ_neg k x
  calc
    besselJZ (-k) x ^ 2 = ‖besselJZ (-k) x‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    _ = ‖besselJZ k x‖ ^ 2 := by rw [h]
    _ = besselJZ k x ^ 2 := by rw [Real.norm_eq_abs, sq_abs]

/-- The absolute first moment of the squared-Bessel coefficients is finite. -/
theorem summable_abs_intCast_mul_besselJZ_sq (x : ℝ) :
    Summable (fun k : ℤ => |(k : ℝ)| * besselJZ k x ^ 2) := by
  have hs0 : Summable (fun k : ℤ => besselJZ k x ^ 2) := by
    simpa only [pow_two, add_zero] using summable_besselGramTerm 0 x
  have hs2 := summable_intCast_sq_mul_besselJZ_sq x
  have hmajor : Summable (fun k : ℤ =>
      (((k : ℝ) ^ 2 + 1) / 2) * besselJZ k x ^ 2) := by
    have h := (hs2.add hs0).mul_left (1 / 2 : ℝ)
    apply h.congr
    intro k
    ring
  apply Summable.of_nonneg_of_le (g := fun k : ℤ => |(k : ℝ)| * besselJZ k x ^ 2)
    (f := fun k : ℤ => (((k : ℝ) ^ 2 + 1) / 2) * besselJZ k x ^ 2)
  · intro k
    positivity
  · intro k
    have hk : |(k : ℝ)| ≤ ((k : ℝ) ^ 2 + 1) / 2 := by
      have hnonneg : 0 ≤ (|(k : ℝ)| - 1) ^ 2 := sq_nonneg _
      nlinarith [abs_nonneg (k : ℝ), sq_abs (k : ℝ)]
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  · exact hmajor

/-- The signed first moment is absolutely summable. -/
theorem summable_intCast_mul_besselJZ_sq (x : ℝ) :
    Summable (fun k : ℤ => (k : ℝ) * besselJZ k x ^ 2) := by
  apply Summable.of_norm_bounded (g := fun k : ℤ => |(k : ℝ)| * besselJZ k x ^ 2)
    (summable_abs_intCast_mul_besselJZ_sq x)
  intro k
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]

/-- **Zero mean.**  Reflection `k ↦ -k` reverses the sign of the first-moment
summand while preserving the squared Bessel weight. -/
theorem tsum_intCast_mul_besselJZ_sq (x : ℝ) :
    (∑' k : ℤ, (k : ℝ) * besselJZ k x ^ 2) = 0 := by
  let f : ℤ → ℝ := fun k => (k : ℝ) * besselJZ k x ^ 2
  have hpoint (k : ℤ) : f (-k) = -f k := by
    dsimp [f]
    rw [besselJZ_sq_neg]
    push_cast
    ring
  have h := (Equiv.neg ℤ).tsum_eq f
  change (∑' k : ℤ, f k) = 0
  have heq : (∑' k : ℤ, f k) = -(∑' k : ℤ, f k) := by
    calc
      (∑' k : ℤ, f k) = ∑' k : ℤ, f (-k) := h.symm
      _ = ∑' k : ℤ, -f k := tsum_congr hpoint
      _ = -(∑' k : ℤ, f k) := tsum_neg
  linarith

end LargestTypicalDegrees
