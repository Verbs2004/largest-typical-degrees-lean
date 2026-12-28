/-
Cumulative tail profiles for integer laws with absolute first moments.

The proof uses finite-support layer-cake identities and an explicitly proved
absolutely convergent double series.  This is the infinite-support extension
of the finite randomized-rounding profile identity.
-/
import IntegerTail

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- Product of two summable real weights is summable on the product index. -/
lemma summable_weight_product {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g) :
    Summable (fun z : ℤ × ℤ => f z.1 * g z.2) :=
  summable_mul_of_summable_norm hf.norm hg.norm

/-- Factorization of a product-indexed sum of weights. -/
lemma tsum_weight_product {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g) :
    (∑' z : ℤ × ℤ, f z.1 * g z.2) = (∑' x, f x) * (∑' y, g y) := by
  rw [(summable_weight_product hf hg).tsum_prod]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]

/-- The tail profile associated with real integer weights. -/
noncomputable def integerTailMean (p : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑' x : ℤ, p x * tailIndicator x i

/-- Positive-part moment of an integer weight function at an integer cutoff. -/
noncomputable def integerPositivePartMoment (p : ℤ → ℝ) (j : ℤ) : ℝ :=
  ∑' x : ℤ, p x * max ((j : ℝ) - (x : ℝ)) 0

/-- The cumulative difference of two tail profiles below `j`. -/
noncomputable def cumulativeTailMean (p q : ℤ → ℝ) (j : ℤ) : ℝ :=
  ∑' i : ℤ, if i < j then integerTailMean p i - integerTailMean q i else 0

section FirstMoment

variable (p q : ℤ → ℝ)
variable (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
variable (hp : Summable p) (hq : Summable q)
variable (hpabs : Summable (fun x : ℤ => |(x : ℝ)| * p x))
variable (hqabs : Summable (fun x : ℤ => |(x : ℝ)| * q x))
variable (hpsum : (∑' x, p x) = 1) (hqsum : (∑' x, q x) = 1)


include hp0 hp in
lemma summable_tail_weight (i : ℤ) : Summable (fun x => p x * tailIndicator x i) := by
  apply Summable.of_norm_bounded hp
  intro x
  rw [norm_mul, Real.norm_of_nonneg (hp0 x)]
  have ht0 : 0 ≤ tailIndicator x i := by
    unfold tailIndicator
    split_ifs <;> norm_num
  have ht1 : tailIndicator x i ≤ 1 := by
    unfold tailIndicator
    split_ifs <;> norm_num
  rw [Real.norm_of_nonneg ht0]
  exact mul_le_of_le_one_right (hp0 x) ht1

include hp0 hp hpabs in
lemma summable_positivePart_weight (j : ℤ) :
    Summable (fun x => p x * max ((j : ℝ) - (x : ℝ)) 0) := by
  have hmajor : Summable (fun x : ℤ => |(j : ℝ)| * p x + |(x : ℝ)| * p x) :=
    (hp.mul_left |(j : ℝ)|).add hpabs
  apply Summable.of_norm_bounded hmajor
  intro x
  have hA0 : 0 ≤ max ((j : ℝ) - (x : ℝ)) 0 := le_max_right _ _
  rw [norm_mul, Real.norm_of_nonneg (hp0 x), Real.norm_of_nonneg hA0]
  apply (mul_le_mul_of_nonneg_left (show max ((j : ℝ) - (x : ℝ)) 0 ≤
    |(j : ℝ)| + |(x : ℝ)| from ?_) (hp0 x)).trans_eq (by ring)
  apply max_le
  · exact (le_abs_self ((j : ℝ) - (x : ℝ))).trans (abs_sub _ _)
  · positivity

include hp0 hq0 hp hq hpsum hqsum in
lemma tsum_pair_tailDifference (i j : ℤ) :
    (∑' z : ℤ × ℤ, p z.1 * q z.2 *
      (if i < j then tailDifference z.1 z.2 i else 0)) =
      if i < j then integerTailMean p i - integerTailMean q i else 0 := by
  by_cases hij : i < j
  · have hf1 := summable_tail_weight p hp0 hp i
    have hf2 := summable_tail_weight q hq0 hq i
    have hs1 : Summable (fun z : ℤ × ℤ =>
        (p z.1 * tailIndicator z.1 i) * q z.2) :=
      summable_weight_product (f := fun x => p x * tailIndicator x i) (g := q) hf1 hq
    have hs2 : Summable (fun z : ℤ × ℤ =>
        p z.1 * (q z.2 * tailIndicator z.2 i)) :=
      summable_weight_product (f := p) (g := fun y => q y * tailIndicator y i) hp hf2
    have hrewrite :
        (∑' z : ℤ × ℤ, p z.1 * q z.2 *
          (if i < j then tailDifference z.1 z.2 i else 0)) =
        ∑' z : ℤ × ℤ, p z.1 * q z.2 * tailDifference z.1 z.2 i := by
      apply tsum_congr
      intro z
      rw [if_pos hij]
    rw [hrewrite, if_pos hij]
    calc
      (∑' z : ℤ × ℤ, p z.1 * q z.2 * tailDifference z.1 z.2 i) =
          (∑' z : ℤ × ℤ, (p z.1 * tailIndicator z.1 i) * q z.2) -
            ∑' z : ℤ × ℤ, p z.1 * (q z.2 * tailIndicator z.2 i) := by
        rw [← hs1.tsum_sub hs2]
        apply tsum_congr
        intro z
        dsimp [tailDifference]
        ring
      _ = ((∑' x, p x * tailIndicator x i) * (∑' y, q y)) -
            ((∑' x, p x) * (∑' y, q y * tailIndicator y i)) := by
        rw [tsum_weight_product hf1 hq, tsum_weight_product hp hf2]
      _ = integerTailMean p i - integerTailMean q i := by
        rw [hpsum, hqsum]
        dsimp [integerTailMean]
        ring
  · simp [hij]

include hp0 hq0 hp hq hpabs hqabs in
lemma summable_abs_pair_distance :
    Summable (fun z : ℤ × ℤ => p z.1 * q z.2 * |(z.1 : ℝ) - (z.2 : ℝ)|) := by
  have hs1 : Summable (fun z : ℤ × ℤ => (|(z.1 : ℝ)| * p z.1) * q z.2) :=
    summable_weight_product hpabs hq
  have hs2 : Summable (fun z : ℤ × ℤ => p z.1 * (|(z.2 : ℝ)| * q z.2)) :=
    summable_weight_product hp hqabs
  apply Summable.of_nonneg_of_le (f := fun z : ℤ × ℤ =>
    (|(z.1 : ℝ)| * p z.1) * q z.2 + p z.1 * (|(z.2 : ℝ)| * q z.2))
  · intro z
    exact mul_nonneg (mul_nonneg (hp0 z.1) (hq0 z.2)) (abs_nonneg _)
  · intro z
    calc
      p z.1 * q z.2 * |(z.1 : ℝ) - (z.2 : ℝ)| ≤
          p z.1 * q z.2 * (|(z.1 : ℝ)| + |(z.2 : ℝ)|) := by
        exact mul_le_mul_of_nonneg_left (abs_sub _ _)
          (mul_nonneg (hp0 z.1) (hq0 z.2))
      _ = (|(z.1 : ℝ)| * p z.1) * q z.2 + p z.1 * (|(z.2 : ℝ)| * q z.2) := by ring
  · exact hs1.add hs2

include hp0 hq0 hp hq hpabs hqabs in
lemma summable_pair_tailDifference_majorant (j : ℤ) :
    Summable (fun w : (ℤ × ℤ) × ℤ => p w.1.1 * q w.1.2 *
      |tailDifference w.1.1 w.1.2 w.2|) := by
  let G : (ℤ × ℤ) × ℤ → ℝ := fun w => p w.1.1 * q w.1.2 *
    |tailDifference w.1.1 w.1.2 w.2|
  change Summable G
  apply (summable_prod_of_nonneg (fun w => by
    exact mul_nonneg (mul_nonneg (hp0 w.1.1) (hq0 w.1.2)) (abs_nonneg _))).2
  constructor
  · intro z
    dsimp [G]
    exact (summable_abs_tailDifference z.1 z.2).mul_left (p z.1 * q z.2)
  · have heq : (fun z : ℤ × ℤ => ∑' i : ℤ, G (z, i)) =
        (fun z : ℤ × ℤ => p z.1 * q z.2 * |(z.1 : ℝ) - (z.2 : ℝ)|) := by
      funext z
      dsimp [G]
      rw [tsum_mul_left, tsum_abs_tailDifference]
    rw [heq]
    exact summable_abs_pair_distance p q hp0 hq0 hp hq hpabs hqabs

include hp0 hq0 hp hq hpabs hqabs in
lemma summable_pair_truncated_tailDifference (j : ℤ) :
    Summable (fun w : (ℤ × ℤ) × ℤ => p w.1.1 * q w.1.2 *
      (if w.2 < j then tailDifference w.1.1 w.1.2 w.2 else 0)) := by
  apply Summable.of_norm_bounded (summable_pair_tailDifference_majorant p q hp0 hq0 hp hq hpabs hqabs j)
  intro w
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (hp0 w.1.1) (hq0 w.1.2))]
  by_cases hi : w.2 < j
  · simp [hi]
  · rw [if_neg hi, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (hp0 w.1.1) (hq0 w.1.2)) (abs_nonneg _)

include hp0 hq0 hp hq hpabs hqabs hpsum hqsum in
/-- **Absolute-convergence justification for cumulative integer profiles.** -/
theorem cumulativeTailMean_eq_positivePartMoment_aux (j : ℤ) :
    cumulativeTailMean p q j =
      ∑' z : ℤ × ℤ, p z.1 * q z.2 *
        (max ((j : ℝ) - (z.2 : ℝ)) 0 - max ((j : ℝ) - (z.1 : ℝ)) 0) := by
  let f : (ℤ × ℤ) → ℤ → ℝ := fun z i => p z.1 * q z.2 *
    (if i < j then tailDifference z.1 z.2 i else 0)
  have hs : Summable (Function.uncurry f) := by
    exact summable_pair_truncated_tailDifference p q hp0 hq0 hp hq hpabs hqabs j
  have hswap :
      (∑' i : ℤ, ∑' z : ℤ × ℤ, p z.1 * q z.2 *
        (if i < j then tailDifference z.1 z.2 i else 0)) =
      (∑' z : ℤ × ℤ, ∑' i : ℤ, p z.1 * q z.2 *
        (if i < j then tailDifference z.1 z.2 i else 0)) := by
    exact hs.tsum_comm
  calc
    cumulativeTailMean p q j =
        ∑' i : ℤ, ∑' z : ℤ × ℤ, p z.1 * q z.2 *
          (if i < j then tailDifference z.1 z.2 i else 0) := by
      unfold cumulativeTailMean
      apply tsum_congr
      intro i
      exact (tsum_pair_tailDifference p q hp0 hq0 hp hq hpsum hqsum i j).symm
    _ = ∑' z : ℤ × ℤ, ∑' i : ℤ, p z.1 * q z.2 *
          (if i < j then tailDifference z.1 z.2 i else 0) := hswap
    _ = ∑' z : ℤ × ℤ, p z.1 * q z.2 *
        (max ((j : ℝ) - (z.2 : ℝ)) 0 - max ((j : ℝ) - (z.1 : ℝ)) 0) := by
      apply tsum_congr
      intro z
      rw [tsum_mul_left, tsum_tailDifference]

end FirstMoment

/-- **Cumulative profile as a difference of positive-part moments.**  This is
the infinite integer layer-cake identity, with normalization retained as an
explicit hypothesis. -/
theorem cumulativeTailMean_eq_positivePartMoment
    (p q : ℤ → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hp : Summable p) (hq : Summable q)
    (hpabs : Summable (fun x : ℤ => |(x : ℝ)| * p x))
    (hqabs : Summable (fun x : ℤ => |(x : ℝ)| * q x))
    (hpsum : (∑' x, p x) = 1) (hqsum : (∑' x, q x) = 1) (j : ℤ) :
    cumulativeTailMean p q j = integerPositivePartMoment q j - integerPositivePartMoment p j := by
  rw [cumulativeTailMean_eq_positivePartMoment_aux p q hp0 hq0 hp hq hpabs hqabs hpsum hqsum j]
  have hpP := summable_positivePart_weight p hp0 hp hpabs j
  have hqP := summable_positivePart_weight q hq0 hq hqabs j
  have hs1 : Summable (fun z : ℤ × ℤ =>
      p z.1 * (q z.2 * max ((j : ℝ) - (z.2 : ℝ)) 0)) :=
    summable_weight_product hp hqP
  have hs2 : Summable (fun z : ℤ × ℤ =>
      (p z.1 * max ((j : ℝ) - (z.1 : ℝ)) 0) * q z.2) :=
    summable_weight_product hpP hq
  calc
    (∑' z : ℤ × ℤ, p z.1 * q z.2 *
        (max ((j : ℝ) - (z.2 : ℝ)) 0 - max ((j : ℝ) - (z.1 : ℝ)) 0)) =
        (∑' z : ℤ × ℤ, p z.1 * (q z.2 * max ((j : ℝ) - (z.2 : ℝ)) 0)) -
          ∑' z : ℤ × ℤ, (p z.1 * max ((j : ℝ) - (z.1 : ℝ)) 0) * q z.2 := by
      rw [← hs1.tsum_sub hs2]
      apply tsum_congr
      intro z
      ring
    _ = ((∑' x, p x) * (∑' y, q y * max ((j : ℝ) - (y : ℝ)) 0)) -
          ((∑' x, p x * max ((j : ℝ) - (x : ℝ)) 0) * (∑' y, q y)) := by
      rw [tsum_weight_product hp hqP, tsum_weight_product hpP hq]
    _ = integerPositivePartMoment q j - integerPositivePartMoment p j := by
      rw [hpsum, hqsum]
      dsimp [integerPositivePartMoment]
      ring

end LargestTypicalDegrees
