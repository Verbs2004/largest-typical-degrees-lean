/-
The factorable first term in the Bessel-kernel crossing estimate.
-/
import EdgeProfileSum

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees.PoissonMean

/-- `1/(t*sqrt(d_i*d_j))`, the first summand in the kernel majorant. -/
noncomputable def edgeFirstTerm (a t : ℝ) (i j : ℤ) : ℝ :=
  1 / (t * Real.sqrt (edgeDistance a t i * edgeDistance a t j))

lemma edgeFirstTerm_eq {a t : ℝ} (ha : 1 ≤ a) (ht : 0 < t) (i j : ℤ) :
    edgeFirstTerm a t i j =
      (1 / t) * edgeWeight a t i * edgeWeight a t j := by
  have hdi : 0 < edgeDistance a t i := by
    dsimp [edgeDistance]
    positivity
  have hdj : 0 < edgeDistance a t j := by
    dsimp [edgeDistance]
    positivity
  unfold edgeFirstTerm edgeWeight
  rw [Real.sqrt_mul hdi.le]
  field_simp [ht.ne', ne_of_gt (Real.sqrt_pos.mpr hdi),
    ne_of_gt (Real.sqrt_pos.mpr hdj)]

/-- Exact factorization of the double sum. -/
lemma sum_edgeFirstTerm_eq {a t : ℝ} (ha : 1 ≤ a) (ht : 0 < t)
    (A B : Finset ℤ) :
    (∑ p ∈ A ×ˢ B, edgeFirstTerm a t p.1 p.2) =
      (1 / t) * (∑ i ∈ A, edgeWeight a t i) *
        (∑ j ∈ B, edgeWeight a t j) := by
  classical
  calc
    (∑ p ∈ A ×ˢ B, edgeFirstTerm a t p.1 p.2) =
        ∑ i ∈ A, ∑ j ∈ B, edgeFirstTerm a t i j :=
      Finset.sum_product A B (fun p => edgeFirstTerm a t p.1 p.2)
    _ = ∑ i ∈ A, ∑ j ∈ B,
        (1 / t) * edgeWeight a t i * edgeWeight a t j := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact edgeFirstTerm_eq ha ht i j
    _ = ∑ i ∈ A, ((1 / t) * edgeWeight a t i) *
        (∑ j ∈ B, edgeWeight a t j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _ = (∑ i ∈ A, (1 / t) * edgeWeight a t i) *
        (∑ j ∈ B, edgeWeight a t j) := by
      rw [← Finset.sum_mul]
    _ = (1 / t) * (∑ i ∈ A, edgeWeight a t i) *
        (∑ j ∈ B, edgeWeight a t j) := by
      rw [← Finset.mul_sum]

lemma edgeWeight_sum_nonneg (a t : ℝ) (A : Finset ℤ) :
    0 ≤ ∑ i ∈ A, edgeWeight a t i := by
  apply Finset.sum_nonneg
  intro i hi
  dsimp [edgeWeight]
  positivity

/-- General finite-set estimate for the factorable kernel term. -/
theorem sum_edgeFirstTerm_le {a t : ℝ} (ha : 1 ≤ a) (ht : 0 < t)
    (A B : Finset ℤ) :
    (∑ p ∈ A ×ˢ B, edgeFirstTerm a t p.1 p.2) ≤
      (81 / t) * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
  rw [sum_edgeFirstTerm_eq ha ht]
  have hA := sum_edgeWeight_le_nine_sqrt ha t A
  have hB := sum_edgeWeight_le_nine_sqrt ha t B
  have hA0 := edgeWeight_sum_nonneg a t A
  have hB0 := edgeWeight_sum_nonneg a t B
  have hprod : (∑ i ∈ A, edgeWeight a t i) * (∑ j ∈ B, edgeWeight a t j) ≤
      (9 * Real.sqrt (A.card : ℝ)) * (9 * Real.sqrt (B.card : ℝ)) :=
    mul_le_mul hA hB hB0 (by positivity)
  have hsqrt : Real.sqrt (A.card : ℝ) * Real.sqrt (B.card : ℝ) =
      Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg A.card)]
  calc
    (1 / t) * (∑ i ∈ A, edgeWeight a t i) * (∑ j ∈ B, edgeWeight a t j) ≤
        (1 / t) * ((9 * Real.sqrt (A.card : ℝ)) *
          (9 * Real.sqrt (B.card : ℝ))) := by
      have h := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 1 / t by positivity)
      nlinarith
    _ = (81 / t) * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) := by
      rw [← hsqrt]
      ring

/-- If both finite sets have at most `9t` elements, the first kernel term is
bounded by the explicit constant `729`, independently of `t`. -/
theorem sum_edgeFirstTerm_le_seven_two_nine {a t : ℝ} (ha : 1 ≤ a) (ht : 0 < t)
    (A B : Finset ℤ) (hA : (A.card : ℝ) ≤ 9 * t) (hB : (B.card : ℝ) ≤ 9 * t) :
    (∑ p ∈ A ×ˢ B, edgeFirstTerm a t p.1 p.2) ≤ 729 := by
  apply (sum_edgeFirstTerm_le ha ht A B).trans
  have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
  have hprod : (A.card : ℝ) * (B.card : ℝ) ≤ (9 * t) ^ 2 := by
    have h := mul_le_mul hA hB hB0 (by positivity : (0 : ℝ) ≤ 9 * t)
    nlinarith
  have hsqrt : Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) ≤ 9 * t := by
    calc
      Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) ≤ Real.sqrt ((9 * t) ^ 2) :=
        Real.sqrt_le_sqrt hprod
      _ = 9 * t := Real.sqrt_sq (by positivity)
  calc
    (81 / t) * Real.sqrt ((A.card : ℝ) * (B.card : ℝ)) ≤ (81 / t) * (9 * t) := by
      exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = 729 := by field_simp [ht.ne']; ring

end LargestTypicalDegrees.PoissonMean
