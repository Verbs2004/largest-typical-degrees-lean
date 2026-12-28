/-
Infinite integer layer-cake identity for the lagged mean profile.
-/
import BesselCorrelationAssembly
import BesselIntervalCentering

open scoped BigOperators Topology Nat Real
open Filter MeasureTheory Set

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The number of integers in the particle--hole layer-cake interval. -/
theorem tsum_tail_pair (z z' : ℤ) (h : ℕ) :
    (∑' j : ℤ, tailIndicator z (j + (h : ℤ)) * (1 - tailIndicator z' j)) =
      intPos (z - z' - (h : ℤ)) := by
  have hpoint (j : ℤ) :
      tailIndicator z (j + (h : ℤ)) * (1 - tailIndicator z' j) =
        if z' ≤ j ∧ j < z - (h : ℤ) then 1 else 0 := by
    have hza : j + (h : ℤ) < z ↔ j < z - (h : ℤ) := by omega
    have hz'' : j < z' ↔ ¬z' ≤ j := by omega
    unfold tailIndicator
    simp only [hza, hz'']
    by_cases hz' : z' ≤ j <;> by_cases hz : j < z - (h : ℤ) <;>
      simp [hz', hz]
  rw [show (∑' j : ℤ, tailIndicator z (j + (h : ℤ)) *
      (1 - tailIndicator z' j)) =
      ∑' j : ℤ, if z' ≤ j ∧ j < z - (h : ℤ) then 1 else 0 from
    tsum_congr hpoint]
  rw [tsum_const_intInterval]
  have heq : z - (h : ℤ) - z' = z - z' - (h : ℤ) := by ring
  rw [heq]
  simp [intPos]

section IntegerWeight

variable (p : ℤ → ℝ)

/-- First-moment summability of a shifted positive-part pair moment. -/
lemma summable_pair_intPos (hp0 : ∀ z, 0 ≤ p z) (hp : Summable p)
    (hpabs : Summable (fun z : ℤ => |(z : ℝ)| * p z)) (h : ℕ) :
    Summable (fun z : ℤ × ℤ => p z.1 * p z.2 *
      intPos (z.1 - z.2 - (h : ℤ))) := by
  let q : ℤ × ℤ → ℝ := fun z => p z.1 * p z.2 *
    intPos (z.1 - z.2 - (h : ℤ))
  let M : ℤ × ℤ → ℝ := fun z =>
    (|(z.1 : ℝ)| * p z.1) * p z.2 +
      p z.1 * (|(z.2 : ℝ)| * p z.2) + (h : ℝ) * (p z.1 * p z.2)
  have hM : Summable M := by
    exact ((summable_weight_product hpabs hp).add
      (summable_weight_product hp hpabs)).add
        ((summable_weight_product hp hp).mul_left (h : ℝ))
  apply Summable.of_nonneg_of_le (f := M) (g := q)
  · intro z
    exact mul_nonneg (mul_nonneg (hp0 _) (hp0 _)) (by
      rw [intPos_eq_max]
      exact le_max_right _ _)
  · intro z
    have hpos : intPos (z.1 - z.2 - (h : ℤ)) ≤
        |(z.1 : ℝ)| + |(z.2 : ℝ)| + (h : ℝ) := by
      rw [intPos_eq_max]
      apply max_le
      · push_cast
        calc
          (z.1 : ℝ) - (z.2 : ℝ) - (h : ℝ) ≤
              |(z.1 : ℝ) - (z.2 : ℝ) - (h : ℝ)| := le_abs_self _
          _ ≤ |(z.1 : ℝ)| + |(z.2 : ℝ)| + (h : ℝ) := by
            have h1 := abs_sub ((z.1 : ℝ) - (z.2 : ℝ)) (h : ℝ)
            have h2 := abs_sub (z.1 : ℝ) (z.2 : ℝ)
            have hh : |(h : ℝ)| = (h : ℝ) := abs_of_nonneg (Nat.cast_nonneg h)
            rw [hh] at h1
            linarith
      · positivity
    have hmul := mul_le_mul_of_nonneg_left hpos (mul_nonneg (hp0 z.1) (hp0 z.2))
    dsimp [q, M]
    calc
      p z.1 * p z.2 * intPos (z.1 - z.2 - (h : ℤ)) ≤
          p z.1 * p z.2 * (|(z.1 : ℝ)| + |(z.2 : ℝ)| + (h : ℝ)) := hmul
      _ = (|(z.1 : ℝ)| * p z.1) * p z.2 +
          p z.1 * (|(z.2 : ℝ)| * p z.2) + (h : ℝ) * (p z.1 * p z.2) := by ring
  · exact hM

lemma summable_pair_abs_intPos (hp0 : ∀ z, 0 ≤ p z) (hp : Summable p)
    (hpabs : Summable (fun z : ℤ => |(z : ℝ)| * p z)) (h : ℕ) :
    Summable (fun z : ℤ × ℤ => p z.1 * p z.2 *
      intPos (|z.1 - z.2| - (h : ℤ))) := by
  let q : ℤ × ℤ → ℝ := fun z => p z.1 * p z.2 *
    intPos (z.1 - z.2 - (h : ℤ))
  let qneg : ℤ × ℤ → ℝ := fun z => p z.1 * p z.2 *
    intPos (-(z.1 - z.2) - (h : ℤ))
  have hq : Summable q := summable_pair_intPos p hp0 hp hpabs h
  have hqneg : Summable qneg := by
    have hs := hq.prod_symm
    apply hs.congr
    intro z
    dsimp [q, qneg]
    ring
  apply (hq.add hqneg).congr
  intro z
  dsimp [q, qneg]
  rw [← intPos_add_neg_sub (z.1 - z.2) h]
  ring

lemma one_sub_integerTailMean (hp0 : ∀ z, 0 ≤ p z) (hp : Summable p)
    (hpsum : (∑' z, p z) = 1) (j : ℤ) :
    1 - integerTailMean p j = ∑' y : ℤ, p y * (1 - tailIndicator y j) := by
  have ht := summable_tail_weight p hp0 hp j
  rw [integerTailMean]
  calc
    1 - (∑' y, p y * tailIndicator y j) =
        (∑' y, p y) - ∑' y, p y * tailIndicator y j := by rw [hpsum]
    _ = ∑' y, (p y - p y * tailIndicator y j) := (hp.tsum_sub ht).symm
    _ = ∑' y, p y * (1 - tailIndicator y j) := by
      apply tsum_congr
      intro y
      ring

/-- Infinite symmetric-weight form of the mean-profile lag identity. -/
theorem tsum_integerTailMean_lag (hp0 : ∀ z, 0 ≤ p z) (hp : Summable p)
    (hpabs : Summable (fun z : ℤ => |(z : ℝ)| * p z))
    (hpsum : (∑' z, p z) = 1) (hsym : ∀ z, p (-z) = p z) (h : ℕ) :
    (∑' j : ℤ, integerTailMean p (j + (h : ℤ)) * (1 - integerTailMean p j)) =
      (1 / 2 : ℝ) * ∑' z : ℤ × ℤ, p z.1 * p z.2 *
        intPos (|z.1 - z.2| - (h : ℤ)) := by
  let F : (ℤ × ℤ) → ℤ → ℝ := fun z j => p z.1 * p z.2 *
    (tailIndicator z.1 (j + (h : ℤ)) * (1 - tailIndicator z.2 j))
  let q : ℤ × ℤ → ℝ := fun z => p z.1 * p z.2 *
    intPos (z.1 - z.2 - (h : ℤ))
  have hpoint (z z' : ℤ) (j : ℤ) :
      tailIndicator z (j + (h : ℤ)) * (1 - tailIndicator z' j) =
        if z' ≤ j ∧ j < z - (h : ℤ) then 1 else 0 := by
    have hza : j + (h : ℤ) < z ↔ j < z - (h : ℤ) := by omega
    have hz'' : j < z' ↔ ¬z' ≤ j := by omega
    unfold tailIndicator
    simp only [hza, hz'']
    by_cases hz' : z' ≤ j <;> by_cases hz : j < z - (h : ℤ) <;>
      simp [hz', hz]
  have hrow (z : ℤ × ℤ) : (∑' j, F z j) = q z := by
    calc
      (∑' j, F z j) = p z.1 * p z.2 * ∑' j,
          tailIndicator z.1 (j + (h : ℤ)) * (1 - tailIndicator z.2 j) := by
        rw [tsum_mul_left]
      _ = q z := by rw [tsum_tail_pair]
  have hFJ : Summable (Function.uncurry F) := by
    apply (summable_prod_of_nonneg (fun w => by
      dsimp [F]
      have h1 : 0 ≤ tailIndicator w.1.1 (w.2 + (h : ℤ)) := by
        unfold tailIndicator
        split_ifs <;> norm_num
      have h2 : 0 ≤ 1 - tailIndicator w.1.2 w.2 := by
        unfold tailIndicator
        split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg (hp0 _) (hp0 _)) (mul_nonneg h1 h2))).2
    constructor
    · intro z
      have hfinite : Summable (fun j : ℤ =>
          tailIndicator z.1 (j + (h : ℤ)) * (1 - tailIndicator z.2 j)) := by
        rw [show (fun j : ℤ => tailIndicator z.1 (j + (h : ℤ)) *
            (1 - tailIndicator z.2 j)) =
            (fun j => if z.2 ≤ j ∧ j < z.1 - (h : ℤ) then 1 else 0) by
          funext j
          exact hpoint z.1 z.2 j]
        apply summable_of_ne_finset_zero (s := Finset.Icc z.2 (z.1 - (h : ℤ)))
        intro j hj
        have hj' : ¬(z.2 ≤ j ∧ j ≤ z.1 - (h : ℤ)) := by
          simpa only [Finset.mem_Icc] using hj
        by_cases hlo : z.2 ≤ j
        · have hhi : ¬j < z.1 - (h : ℤ) := by
            intro hlt
            exact hj' ⟨hlo, by omega⟩
          simp [hlo, hhi]
        · simp [hlo]
      change Summable (fun j : ℤ => p z.1 * p z.2 *
        (tailIndicator z.1 (j + (h : ℤ)) * (1 - tailIndicator z.2 j)))
      exact hfinite.mul_left (p z.1 * p z.2)
    · change Summable (fun z => ∑' j, F z j)
      rw [show (fun z => ∑' j, F z j) = q from funext hrow]
      exact summable_pair_intPos p hp0 hp hpabs h
  have hprod (j : ℤ) :
      integerTailMean p (j + (h : ℤ)) * (1 - integerTailMean p j) =
        ∑' z : ℤ × ℤ, F z j := by
    rw [one_sub_integerTailMean p hp0 hp hpsum j, integerTailMean]
    have h1 := summable_tail_weight p hp0 hp (j + (h : ℤ))
    have h2 : Summable (fun y => p y * (1 - tailIndicator y j)) := by
      have hm := summable_tail_weight p hp0 hp j
      exact (hp.sub hm).congr (fun y => by ring)
    rw [tsum_mul_tsum_of_summable_norm h1.norm h2.norm]
    apply tsum_congr
    intro z
    dsimp [F]
    ring
  have hS : (∑' j : ℤ, integerTailMean p (j + (h : ℤ)) *
      (1 - integerTailMean p j)) = ∑' z : ℤ × ℤ, q z := by
    calc
      _ = ∑' j : ℤ, ∑' z : ℤ × ℤ, F z j := by
        apply tsum_congr
        exact hprod
      _ = ∑' z : ℤ × ℤ, ∑' j : ℤ, F z j := hFJ.tsum_comm
      _ = ∑' z : ℤ × ℤ, q z := by
        apply tsum_congr
        exact hrow
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ)
  let qneg : ℤ × ℤ → ℝ := fun z => p z.1 * p z.2 *
    intPos (-(z.1 - z.2) - (h : ℤ))
  have hqe (z : ℤ × ℤ) : q (e z) = qneg z := by
    change p (-z.1) * p (-z.2) * intPos ((-z.1) - (-z.2) - (h : ℤ)) = _
    rw [hsym, hsym]
    congr 2
    ring
  have hq : Summable q := by
    dsimp [q]
    exact summable_pair_intPos p hp0 hp hpabs h
  have hqneg : Summable qneg := by
    have he : Summable (q ∘ e) := (e.summable_iff).2 hq
    exact he.congr hqe
  have hneg : (∑' z, qneg z) = ∑' z, q z := by
    calc
      (∑' z, qneg z) = ∑' z, q (e z) := by
        apply tsum_congr
        intro z
        exact (hqe z).symm
      _ = ∑' z, q z := e.tsum_eq q
  have habs : (∑' z : ℤ × ℤ, p z.1 * p z.2 *
      intPos (|z.1 - z.2| - (h : ℤ))) = (∑' z, q z) + ∑' z, q z := by
    calc
      _ = ∑' z : ℤ × ℤ, (q z + qneg z) := by
        apply tsum_congr
        intro z
        dsimp [q, qneg]
        rw [← intPos_add_neg_sub (z.1 - z.2) h]
        ring
      _ = (∑' z, q z) + ∑' z, qneg z := hq.tsum_add hqneg
      _ = (∑' z, q z) + ∑' z, q z := by rw [hneg]
  rw [hS, habs]
  ring

/-- Summability of the individual lagged mean-profile terms. -/
theorem summable_integerTailMean_lag_terms (hp0 : ∀ z, 0 ≤ p z) (hp : Summable p)
    (hpabs : Summable (fun z : ℤ => |(z : ℝ)| * p z))
    (hpsum : (∑' z, p z) = 1) (h : ℕ) :
    Summable (fun j : ℤ => integerTailMean p (j + (h : ℤ)) *
      (1 - integerTailMean p j)) := by
  let F : (ℤ × ℤ) → ℤ → ℝ := fun z j => p z.1 * p z.2 *
    (tailIndicator z.1 (j + (h : ℤ)) * (1 - tailIndicator z.2 j))
  let q : ℤ × ℤ → ℝ := fun z => p z.1 * p z.2 *
    intPos (z.1 - z.2 - (h : ℤ))
  have hpoint (z z' : ℤ) (j : ℤ) :
      tailIndicator z (j + (h : ℤ)) * (1 - tailIndicator z' j) =
        if z' ≤ j ∧ j < z - (h : ℤ) then 1 else 0 := by
    have hza : j + (h : ℤ) < z ↔ j < z - (h : ℤ) := by omega
    have hz'' : j < z' ↔ ¬z' ≤ j := by omega
    unfold tailIndicator
    simp only [hza, hz'']
    by_cases hz' : z' ≤ j <;> by_cases hz : j < z - (h : ℤ) <;>
      simp [hz', hz]
  have hrow (z : ℤ × ℤ) : (∑' j, F z j) = q z := by
    calc
      (∑' j, F z j) = p z.1 * p z.2 * ∑' j,
          tailIndicator z.1 (j + (h : ℤ)) * (1 - tailIndicator z.2 j) := by
        rw [tsum_mul_left]
      _ = q z := by rw [tsum_tail_pair]
  have hFJ : Summable (Function.uncurry F) := by
    apply (summable_prod_of_nonneg (fun w => by
      dsimp [F]
      have h1 : 0 ≤ tailIndicator w.1.1 (w.2 + (h : ℤ)) := by
        unfold tailIndicator
        split_ifs <;> norm_num
      have h2 : 0 ≤ 1 - tailIndicator w.1.2 w.2 := by
        unfold tailIndicator
        split_ifs <;> norm_num
      exact mul_nonneg (mul_nonneg (hp0 _) (hp0 _)) (mul_nonneg h1 h2))).2
    constructor
    · intro z
      have hfinite : Summable (fun j : ℤ =>
          tailIndicator z.1 (j + (h : ℤ)) * (1 - tailIndicator z.2 j)) := by
        rw [show (fun j : ℤ => tailIndicator z.1 (j + (h : ℤ)) *
            (1 - tailIndicator z.2 j)) =
            (fun j => if z.2 ≤ j ∧ j < z.1 - (h : ℤ) then 1 else 0) by
          funext j
          exact hpoint z.1 z.2 j]
        apply summable_of_ne_finset_zero (s := Finset.Icc z.2 (z.1 - (h : ℤ)))
        intro j hj
        have hj' : ¬(z.2 ≤ j ∧ j ≤ z.1 - (h : ℤ)) := by
          simpa only [Finset.mem_Icc] using hj
        by_cases hlo : z.2 ≤ j
        · have hhi : ¬j < z.1 - (h : ℤ) := by
            intro hlt
            exact hj' ⟨hlo, by omega⟩
          simp [hlo, hhi]
        · simp [hlo]
      change Summable (fun j : ℤ => p z.1 * p z.2 *
        (tailIndicator z.1 (j + (h : ℤ)) * (1 - tailIndicator z.2 j)))
      exact hfinite.mul_left (p z.1 * p z.2)
    · change Summable (fun z => ∑' j, F z j)
      rw [show (fun z => ∑' j, F z j) = q from funext hrow]
      exact summable_pair_intPos p hp0 hp hpabs h
  have hprod (j : ℤ) :
      integerTailMean p (j + (h : ℤ)) * (1 - integerTailMean p j) =
        ∑' z : ℤ × ℤ, F z j := by
    rw [one_sub_integerTailMean p hp0 hp hpsum j, integerTailMean]
    have h1 := summable_tail_weight p hp0 hp (j + (h : ℤ))
    have h2 : Summable (fun y => p y * (1 - tailIndicator y j)) := by
      have hm := summable_tail_weight p hp0 hp j
      exact (hp.sub hm).congr (fun y => by ring)
    rw [tsum_mul_tsum_of_summable_norm h1.norm h2.norm]
    apply tsum_congr
    intro z
    dsimp [F]
    ring
  have hs := hFJ.prod_symm.prod
  apply hs.congr
  intro j
  exact (hprod j).symm

end IntegerWeight

/-- The actual squared-Bessel mean-profile lag identity. -/
theorem tsum_besselMeanProfile_lag (t : ℝ) (h : ℕ) :
    (∑' j : ℤ, besselMeanProfile t (j + (h : ℤ)) *
      (1 - besselMeanProfile t j)) =
    (1 / 2 : ℝ) * ∑' z : ℤ × ℤ, besselSquareWeight t z.1 * besselSquareWeight t z.2 *
      intPos (|z.1 - z.2| - (h : ℤ)) := by
  have h := tsum_integerTailMean_lag (besselSquareWeight t)
    (fun z => sq_nonneg (besselJZ z (2 * t)))
    (summable_besselJZ_sq (2 * t))
    (summable_abs_intCast_mul_besselJZ_sq (2 * t))
    (tsum_besselJZ_sq (2 * t))
    (fun z => besselJZ_sq_neg z (2 * t)) h
  simpa only [integerTailMean_besselSquareWeight] using h

lemma intPos_abs_sub_le (x y : ℤ) (h : ℕ) :
    intPos (|x - y| - (h : ℤ)) ≤ |(x : ℝ) - (y : ℝ)| + (h : ℝ) := by
  rw [intPos_eq_max]
  apply max_le
  · push_cast
    have hh : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
    linarith
  · positivity

lemma integrable_intPos_abs_besselPair (t : ℝ) (h : ℕ) :
    Integrable (fun z : ℤ × ℤ => intPos (|z.1 - z.2| - (h : ℤ)))
      (besselPairMeasure t) := by
  have hD : Integrable (fun z : ℤ × ℤ => |((besselPairDifference z : ℤ) : ℝ)|)
      (besselPairMeasure t) := by
    simpa only [pow_one] using integrable_besselPairDifference_abs_pow 1 t
  have hmajor := hD.add (integrable_const (h : ℝ))
  apply Integrable.mono' hmajor Measurable.of_discrete.aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_of_nonneg (by rw [intPos_eq_max]; exact le_max_right _ _)]
  simpa only [Pi.add_apply, besselPairDifference, Int.cast_sub] using
    intPos_abs_sub_le z.1 z.2 h

lemma integrable_intPos_abs_besselPair_right (t : ℝ) (h : ℕ) (x : ℤ) :
    Integrable (fun y : ℤ => intPos (|x - y| - (h : ℤ)))
      (besselSquarePMF t).toMeasure := by
  have hy : Integrable (fun y : ℤ => |(y : ℝ)|) (besselSquarePMF t).toMeasure := by
    simpa only [pow_one] using (integrable_intCast_pow_besselSquarePMF 1 t).abs
  have hmajor : Integrable (fun y : ℤ => |(x : ℝ)| + |(y : ℝ)| + (h : ℝ))
      (besselSquarePMF t).toMeasure :=
    ((integrable_const _).add hy).add (integrable_const _)
  apply Integrable.mono' hmajor Measurable.of_discrete.aestronglyMeasurable
  filter_upwards [] with y
  rw [Real.norm_of_nonneg (by rw [intPos_eq_max]; exact le_max_right _ _)]
  exact (intPos_abs_sub_le x y h).trans (by
    have hh := abs_sub (x : ℝ) (y : ℝ)
    linarith)

/-- Product PMF integral as an absolutely convergent pair series. -/
theorem integral_intPos_abs_besselPair (t : ℝ) (h : ℕ) :
    (∫ z : ℤ × ℤ, intPos (|z.1 - z.2| - (h : ℤ)) ∂besselPairMeasure t) =
      ∑' z : ℤ × ℤ, besselSquareWeight t z.1 * besselSquareWeight t z.2 *
        intPos (|z.1 - z.2| - (h : ℤ)) := by
  let F : ℤ × ℤ → ℝ := fun z => intPos (|z.1 - z.2| - (h : ℤ))
  have hF : Integrable F (besselPairMeasure t) := integrable_intPos_abs_besselPair t h
  have hs : Summable (fun z : ℤ × ℤ => besselSquareWeight t z.1 *
      besselSquareWeight t z.2 * F z) :=
    summable_pair_abs_intPos (besselSquareWeight t)
      (fun z => sq_nonneg (besselJZ z (2 * t)))
      (summable_besselJZ_sq (2 * t))
      (summable_abs_intCast_mul_besselJZ_sq (2 * t)) h
  change (∫ z, F z ∂(besselSquarePMF t).toMeasure.prod
    (besselSquarePMF t).toMeasure) = _
  rw [integral_prod _ hF, hs.tsum_prod]
  have hout := hF.integral_prod_left
  rw [PMF.integral_eq_tsum _ _ hout]
  apply tsum_congr
  intro x
  have hx : Integrable (fun y : ℤ => F (x, y)) (besselSquarePMF t).toMeasure :=
    integrable_intPos_abs_besselPair_right t h x
  rw [PMF.integral_eq_tsum _ _ hx]
  simp only [smul_eq_mul, besselSquarePMF_apply_toReal, besselSquareWeight]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro y
  ring

/-- Mean-profile lag identity with the accepted product-measure integral. -/
theorem tsum_besselMeanProfile_lag_integral (t : ℝ) (h : ℕ) :
    (∑' j : ℤ, besselMeanProfile t (j + (h : ℤ)) *
      (1 - besselMeanProfile t j)) =
    (1 / 2 : ℝ) * ∫ z : ℤ × ℤ, intPos (|z.1 - z.2| - (h : ℤ))
      ∂besselPairMeasure t := by
  rw [tsum_besselMeanProfile_lag, integral_intPos_abs_besselPair]

/-- Fixed-lag summability for the actual Bessel mean profile. -/
theorem summable_besselMeanProfile_lag_terms (t : ℝ) (h : ℕ) :
    Summable (fun j : ℤ => besselMeanProfile t (j + (h : ℤ)) *
      (1 - besselMeanProfile t j)) := by
  have hs := summable_integerTailMean_lag_terms (besselSquareWeight t)
    (fun z => sq_nonneg (besselJZ z (2 * t)))
    (summable_besselJZ_sq (2 * t))
    (summable_abs_intCast_mul_besselJZ_sq (2 * t))
    (tsum_besselJZ_sq (2 * t)) h
  simpa only [integerTailMean_besselSquareWeight] using hs

end LargestTypicalDegrees
