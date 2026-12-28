/-
Nonlinear statistics of a finite Poisson-binomial count.  The proof is a
finite induction over independent coordinates.  At an inserted coordinate,
the induction hypotheses for a rank function and its unit shift combine with
the two-point bound from `BinaryMGF`.
-/
import BinaryMGF

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees.Concentration.Phase7

variable {ι : Type*} [DecidableEq ι]

/-- Bernoulli product weight on subsets of a finite index set `s`. -/
noncomputable def partialBernoulliWeight (s : Finset ι) (q : ι → ℝ)
    (T : Finset ι) : ℝ :=
  (∏ i ∈ T, q i) * ∏ i ∈ s \ T, (1 - q i)

/-- Expectation of a rank statistic under the product Bernoulli law on `s`. -/
noncomputable def rankExpectation (s : Finset ι) (q : ι → ℝ) (φ : ℕ → ℝ) : ℝ :=
  ∑ T ∈ s.powerset, partialBernoulliWeight s q T * φ T.card

/-- Sum of the success probabilities on `s`. -/
noncomputable def rankMean (s : Finset ι) (q : ι → ℝ) : ℝ := ∑ i ∈ s, q i

lemma partialBernoulliWeight_nonneg {s : Finset ι} {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (T : Finset ι) :
    0 ≤ partialBernoulliWeight s q T := by
  unfold partialBernoulliWeight
  exact mul_nonneg (Finset.prod_nonneg fun i _ => hq0 i)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hq1 i))

lemma sum_partialBernoulliWeight (s : Finset ι) (q : ι → ℝ) :
    ∑ T ∈ s.powerset, partialBernoulliWeight s q T = 1 := by
  unfold partialBernoulliWeight
  rw [← Finset.prod_add]
  simp

lemma rankMean_insert {a : ι} {s : Finset ι} (ha : a ∉ s) (q : ι → ℝ) :
    rankMean (insert a s) q = q a + rankMean s q := by
  simp [rankMean, ha]

lemma partialBernoulliWeight_insert_of_mem {a : ι} {s T : Finset ι}
    (ha : a ∉ s) (hT : T ∈ s.powerset) (q : ι → ℝ) :
    partialBernoulliWeight (insert a s) q (insert a T) =
      q a * partialBernoulliWeight s q T := by
  have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
  have hdiff : insert a s \ insert a T = s \ T := by
    ext x
    by_cases hxa : x = a <;> simp [hxa, ha, haT]
  unfold partialBernoulliWeight
  rw [hdiff, Finset.prod_insert haT]
  ring

lemma partialBernoulliWeight_insert_of_not_mem {a : ι} {s T : Finset ι}
    (ha : a ∉ s) (hT : T ∈ s.powerset) (q : ι → ℝ) :
    partialBernoulliWeight (insert a s) q T =
      (1 - q a) * partialBernoulliWeight s q T := by
  have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
  have hdiff : insert a s \ T = insert a (s \ T) := by
    ext x
    by_cases hxa : x = a <;> simp [hxa, haT]
  have haDiff : a ∉ s \ T := by simp [ha]
  unfold partialBernoulliWeight
  rw [hdiff, Finset.prod_insert haDiff]
  ring

/-- One-coordinate recurrence for rank expectations. -/
lemma rankExpectation_insert {a : ι} {s : Finset ι} (ha : a ∉ s)
    (q : ι → ℝ) (φ : ℕ → ℝ) :
    rankExpectation (insert a s) q φ =
      q a * rankExpectation s q (fun n => φ (n + 1)) +
        (1 - q a) * rankExpectation s q φ := by
  unfold rankExpectation
  rw [Finset.sum_powerset_insert ha]
  have hfirst : (∑ T ∈ s.powerset,
      partialBernoulliWeight (insert a s) q T * φ T.card) =
      (1 - q a) * ∑ T ∈ s.powerset, partialBernoulliWeight s q T * φ T.card := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    rw [partialBernoulliWeight_insert_of_not_mem ha hT]
    ring
  have hsecond : (∑ T ∈ s.powerset,
      partialBernoulliWeight (insert a s) q (insert a T) * φ (insert a T).card) =
      q a * ∑ T ∈ s.powerset, partialBernoulliWeight s q T * φ (T.card + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
    rw [partialBernoulliWeight_insert_of_mem ha hT, Finset.card_insert_of_notMem haT]
    ring
  rw [hfirst, hsecond]
  ring

lemma rankExpectation_add_const (s : Finset ι) (q : ι → ℝ) (φ : ℕ → ℝ) (c : ℝ) :
    rankExpectation s q (fun n => φ n + c) = rankExpectation s q φ + c := by
  unfold rankExpectation
  have h := sum_partialBernoulliWeight s q
  calc
    (∑ T ∈ s.powerset, partialBernoulliWeight s q T * (φ T.card + c)) =
        (∑ T ∈ s.powerset, partialBernoulliWeight s q T * φ T.card) +
          c * ∑ T ∈ s.powerset, partialBernoulliWeight s q T := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro T hT
            ring
    _ = (∑ T ∈ s.powerset, partialBernoulliWeight s q T * φ T.card) + c := by rw [h, mul_one]

lemma rankExpectation_card (s : Finset ι) (q : ι → ℝ) :
    rankExpectation s q (fun n => n) = rankMean s q := by
  induction s using Finset.induction_on with
  | empty => simp [rankExpectation, partialBernoulliWeight, rankMean]
  | @insert a s ha ih =>
      rw [rankExpectation_insert ha, rankMean_insert ha, ih]
      have hshift : rankExpectation s q (fun n => ((n + 1 : ℕ) : ℝ)) =
          rankExpectation s q (fun n => n) + 1 := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          rankExpectation_add_const s q (fun n => n) 1
      rw [hshift, ih]
      ring

/-- Adjacent-unit Lipschitz bounds pass from a rank function to the difference
between its expectation and the expectation of its unit shift. -/
lemma abs_rankExpectation_shift_sub_le {s : Finset ι} {q : ι → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) {φ : ℕ → ℝ}
    (hφ : ∀ k, |φ (k + 1) - φ k| ≤ 1) :
    |rankExpectation s q (fun n => φ (n + 1)) - rankExpectation s q φ| ≤ 1 := by
  have heq : rankExpectation s q (fun n => φ (n + 1)) - rankExpectation s q φ =
      ∑ T ∈ s.powerset, partialBernoulliWeight s q T *
        (φ (T.card + 1) - φ T.card) := by
    unfold rankExpectation
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro T hT
    ring
  rw [heq]
  calc
    |∑ T ∈ s.powerset, partialBernoulliWeight s q T *
        (φ (T.card + 1) - φ T.card)| ≤
      ∑ T ∈ s.powerset, |partialBernoulliWeight s q T *
        (φ (T.card + 1) - φ T.card)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ s.powerset, partialBernoulliWeight s q T := by
      apply Finset.sum_le_sum
      intro T hT
      have hw := partialBernoulliWeight_nonneg (s := s) hq0 hq1 T
      rw [abs_mul, abs_of_nonneg hw]
      calc
        partialBernoulliWeight s q T * |φ (T.card + 1) - φ T.card| ≤
            partialBernoulliWeight s q T * 1 :=
          mul_le_mul_of_nonneg_left (hφ T.card) hw
        _ = partialBernoulliWeight s q T := mul_one _
    _ = 1 := sum_partialBernoulliWeight s q

/-- Algebraic form of the centered two-point factor used in the induction. -/
lemma binaryCenteredMGF_factor (q A B t : ℝ) :
    q * Real.exp (t * A) + (1 - q) * Real.exp (t * B) =
      Real.exp (t * (q * A + (1 - q) * B)) * binaryCenteredMGF q (A - B) t := by
  unfold binaryCenteredMGF
  rw [mul_add]
  have hA : Real.exp (t * (q * A + (1 - q) * B)) *
      Real.exp (t * ((1 - q) * (A - B))) = Real.exp (t * A) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hB : Real.exp (t * (q * A + (1 - q) * B)) *
      Real.exp (t * (-q * (A - B))) = Real.exp (t * B) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    q * Real.exp (t * A) + (1 - q) * Real.exp (t * B) =
        q * (Real.exp (t * (q * A + (1 - q) * B)) *
          Real.exp (t * ((1 - q) * (A - B)))) +
        (1 - q) * (Real.exp (t * (q * A + (1 - q) * B)) *
          Real.exp (t * (-q * (A - B)))) := by rw [hA, hB]
    _ = _ := by ring

/-- **Poisson-binomial nonlinear MGF bound.**  For every adjacent-Lipschitz
rank function `φ`, the centered exponential moment is bounded by the Poisson
kernel with parameter equal to the sum of the Bernoulli means. -/
theorem rankExpectation_exp_le (s : Finset ι) (q : ι → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (φ : ℕ → ℝ)
    (hφ : ∀ k, |φ (k + 1) - φ k| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    rankExpectation s q (fun n => Real.exp (t * φ n)) ≤
      Real.exp (t * rankExpectation s q φ + rankMean s q * poissonExpKernel t) := by
  induction s using Finset.induction_on generalizing φ with
  | empty => simp [rankExpectation, partialBernoulliWeight, rankMean]
  | @insert a s ha ih =>
      let ψ : ℕ → ℝ := fun n => φ (n + 1)
      have hψ : ∀ k, |ψ (k + 1) - ψ k| ≤ 1 := by
        intro k
        exact hφ (k + 1)
      have ihφ := ih φ hφ
      have ihψ := ih ψ hψ
      rw [rankExpectation_insert ha, rankExpectation_insert ha, rankMean_insert ha]
      change q a * rankExpectation s q (fun n => Real.exp (t * ψ n)) +
          (1 - q a) * rankExpectation s q (fun n => Real.exp (t * φ n)) ≤ _
      let A := rankExpectation s q ψ
      let B := rankExpectation s q φ
      let m := rankMean s q
      have hAB : |A - B| ≤ 1 := abs_rankExpectation_shift_sub_le hq0 hq1 hφ
      calc
        q a * rankExpectation s q (fun n => Real.exp (t * ψ n)) +
            (1 - q a) * rankExpectation s q (fun n => Real.exp (t * φ n)) ≤
          q a * Real.exp (t * A + m * poissonExpKernel t) +
            (1 - q a) * Real.exp (t * B + m * poissonExpKernel t) := by
              exact add_le_add (mul_le_mul_of_nonneg_left ihψ (hq0 a))
                (mul_le_mul_of_nonneg_left ihφ (sub_nonneg.mpr (hq1 a)))
        _ = Real.exp (m * poissonExpKernel t) *
            (q a * Real.exp (t * A) + (1 - q a) * Real.exp (t * B)) := by
              rw [Real.exp_add, Real.exp_add]
              ring
        _ = Real.exp (m * poissonExpKernel t + t * (q a * A + (1 - q a) * B)) *
            binaryCenteredMGF (q a) (A - B) t := by
              rw [binaryCenteredMGF_factor, Real.exp_add]
              ring
        _ ≤ Real.exp (m * poissonExpKernel t + t * (q a * A + (1 - q a) * B)) *
            Real.exp (q a * (1 - q a) * poissonExpKernel t) := by
              exact mul_le_mul_of_nonneg_left
                (binaryCenteredMGF_le (hq0 a) (hq1 a) hAB ht) (Real.exp_pos _).le
        _ ≤ Real.exp (m * poissonExpKernel t + t * (q a * A + (1 - q a) * B)) *
            Real.exp (q a * poissonExpKernel t) := by
              apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
              apply Real.exp_le_exp.mpr
              apply mul_le_mul_of_nonneg_right _ (poissonExpKernel_nonneg ht)
              nlinarith [hq0 a, hq1 a]
        _ = Real.exp (t * (q a * A + (1 - q a) * B) +
            (q a + m) * poissonExpKernel t) := by
              rw [← Real.exp_add]
              congr 1
              ring

end LargestTypicalDegrees.Concentration.Phase7
