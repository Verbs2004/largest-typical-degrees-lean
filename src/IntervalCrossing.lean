/-
Finite interval-crossing combinatorics.

At ordered distance n, at most 2*min(h,n) pairs cross an integer interval of
length h.  This is the discrete counting ingredient in logarithmic crossing
variance estimates.  No kernel or determinantal hypothesis is needed.
-/
import Mathlib

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees.Concentration

/-- Crossing pairs in the positive orientation, at exact distance `n`. -/
noncomputable def rightCrossingFiber (a : ℤ) (h : ℕ) (J : Finset ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Ico a (a + (h : ℤ))) ×ˢ J).filter (fun p =>
    p.2 ∉ Finset.Ico a (a + (h : ℤ)) ∧ p.1 - p.2 = (n : ℤ))

/-- Crossing pairs in the negative orientation, at exact distance `n`. -/
noncomputable def leftCrossingFiber (a : ℤ) (h : ℕ) (J : Finset ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Ico a (a + (h : ℤ))) ×ˢ J).filter (fun p =>
    p.2 ∉ Finset.Ico a (a + (h : ℤ)) ∧ p.2 - p.1 = (n : ℤ))

/-- Positive-orientation crossing pairs are determined by a first coordinate
among the first `min(h,n)` sites of the interval. -/
lemma card_rightCrossingFiber_le (a : ℤ) (h : ℕ) (J : Finset ℤ) (n : ℕ) :
    (rightCrossingFiber a h J n).card ≤ min h n := by
  let s := rightCrossingFiber a h J n
  let T := Finset.Ico a (a + ((min h n : ℕ) : ℤ))
  have hcard : s.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun p => p.1)
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hmem := Finset.mem_product.mp hp'.1
      have hi := Finset.mem_Ico.mp hmem.1
      have hout : p.2 ∉ Finset.Ico a (a + (h : ℤ)) := hp'.2.1
      have hd : p.1 - p.2 = (n : ℤ) := hp'.2.2
      apply Finset.mem_Ico.mpr
      refine ⟨hi.1, ?_⟩
      have hnlt : p.1 < a + (n : ℤ) := by
        by_contra hnot
        have hn : a + (n : ℤ) ≤ p.1 := le_of_not_gt hnot
        have hj : p.2 ∈ Finset.Ico a (a + (h : ℤ)) :=
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact hout hj
      rcases le_total h n with hhn | hnh
      · rw [Nat.min_eq_left hhn]
        exact hi.2
      · rw [Nat.min_eq_right hnh]
        exact hnlt
    · intro p hp q hq hpq
      have hdp := (Finset.mem_filter.mp hp).2.2
      have hdq := (Finset.mem_filter.mp hq).2.2
      apply Prod.ext
      · exact hpq
      · dsimp at hpq ⊢
        omega
  calc
    s.card ≤ T.card := hcard
    _ = min h n := by
      dsimp [T]
      rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]

/-- Negative-orientation crossing pairs are determined by a first coordinate
among the last `min(h,n)` sites of the interval. -/
lemma card_leftCrossingFiber_le (a : ℤ) (h : ℕ) (J : Finset ℤ) (n : ℕ) :
    (leftCrossingFiber a h J n).card ≤ min h n := by
  let s := leftCrossingFiber a h J n
  let T := Finset.Ico (a + (h : ℤ) - ((min h n : ℕ) : ℤ)) (a + (h : ℤ))
  have hcard : s.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun p => p.1)
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hmem := Finset.mem_product.mp hp'.1
      have hi := Finset.mem_Ico.mp hmem.1
      have hout : p.2 ∉ Finset.Ico a (a + (h : ℤ)) := hp'.2.1
      have hd : p.2 - p.1 = (n : ℤ) := hp'.2.2
      apply Finset.mem_Ico.mpr
      refine ⟨?_, hi.2⟩
      have hnlt : a + (h : ℤ) - (n : ℤ) ≤ p.1 := by
        by_contra hnot
        have hn : p.1 < a + (h : ℤ) - (n : ℤ) := lt_of_not_ge hnot
        have hj : p.2 ∈ Finset.Ico a (a + (h : ℤ)) :=
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact hout hj
      rcases le_total h n with hhn | hnh
      · rw [Nat.min_eq_left hhn]
        simpa using hi.1
      · rw [Nat.min_eq_right hnh]
        exact hnlt
    · intro p hp q hq hpq
      have hdp := (Finset.mem_filter.mp hp).2.2
      have hdq := (Finset.mem_filter.mp hq).2.2
      apply Prod.ext
      · exact hpq
      · dsimp at hpq ⊢
        omega
  calc
    s.card ≤ T.card := hcard
    _ = min h n := by
      dsimp [T]
      rw [Int.card_Ico]
      have heq : a + (h : ℤ) - (a + (h : ℤ) - ((min h n : ℕ) : ℤ)) =
          ((min h n : ℕ) : ℤ) := by ring
      rw [heq, Int.toNat_natCast]

/-- All crossing pairs from a finite ambient set `J`. -/
noncomputable def crossingPairs (a : ℤ) (h : ℕ) (J : Finset ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Ico a (a + (h : ℤ))) ×ˢ J).filter (fun p =>
    p.2 ∉ Finset.Ico a (a + (h : ℤ)))

/-- Crossing pairs at exact ordered distance `n`. -/
noncomputable def crossingFiber (a : ℤ) (h : ℕ) (J : Finset ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  (crossingPairs a h J).filter (fun p => (p.1 - p.2).natAbs = n)

lemma crossingFiber_subset_union (a : ℤ) (h : ℕ) (J : Finset ℤ) (n : ℕ) :
    crossingFiber a h J n ⊆ rightCrossingFiber a h J n ∪ leftCrossingFiber a h J n := by
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hcross := Finset.mem_filter.mp hp'.1
  have hdist : (p.1 - p.2).natAbs = n := hp'.2
  rcases Int.natAbs_eq_iff.mp hdist with hd | hd
  · apply Finset.mem_union_left
    exact Finset.mem_filter.mpr ⟨hcross.1, hcross.2, hd⟩
  · apply Finset.mem_union_right
    exact Finset.mem_filter.mpr ⟨hcross.1, hcross.2, by omega⟩

/-- Exact distance-fiber bound for crossing an integer interval. -/
theorem card_crossingFiber_le (a : ℤ) (h : ℕ) (J : Finset ℤ) (n : ℕ) :
    (crossingFiber a h J n).card ≤ 2 * min h n := by
  calc
    (crossingFiber a h J n).card ≤
        (rightCrossingFiber a h J n ∪ leftCrossingFiber a h J n).card :=
      Finset.card_le_card (crossingFiber_subset_union a h J n)
    _ ≤ (rightCrossingFiber a h J n).card + (leftCrossingFiber a h J n).card :=
      Finset.card_union_le _ _
    _ ≤ min h n + min h n :=
      add_le_add (card_rightCrossingFiber_le a h J n) (card_leftCrossingFiber_le a h J n)
    _ = 2 * min h n := by omega

/-- A nonnegative kernel majorized by `M/n^2` on its distance-`n` fiber has the
corresponding explicit crossing-sum bound. -/
theorem sum_crossingFiber_le {M : ℝ} (hM : 0 ≤ M) (a : ℤ) (h : ℕ)
    (J : Finset ℤ) (n : ℕ) (w : ℤ × ℤ → ℝ)
    (hwbound : ∀ p ∈ crossingFiber a h J n, w p ≤ M / (n : ℝ)^2) :
    (∑ p ∈ crossingFiber a h J n, w p) ≤
      ((2 * min h n : ℕ) : ℝ) * (M / (n : ℝ)^2) := by
  have hcoef : 0 ≤ M / (n : ℝ)^2 := div_nonneg hM (sq_nonneg _)
  calc
    (∑ p ∈ crossingFiber a h J n, w p) ≤
        (crossingFiber a h J n).card • (M / (n : ℝ)^2) :=
      Finset.sum_le_card_nsmul _ _ _ hwbound
    _ = ((crossingFiber a h J n).card : ℝ) * (M / (n : ℝ)^2) := by
      rw [nsmul_eq_mul]
    _ ≤ ((2 * min h n : ℕ) : ℝ) * (M / (n : ℝ)^2) := by
      apply mul_le_mul_of_nonneg_right _ hcoef
      exact_mod_cast card_crossingFiber_le a h J n

/-- Fiberwise decomposition of any weighted finite crossing sum. -/
lemma sum_crossingPairs_eq_sum_fibers (a : ℤ) (h : ℕ) (J : Finset ℤ)
    (D : ℕ) (w : ℤ × ℤ → ℝ)
    (hD : ∀ p ∈ crossingPairs a h J, (p.1 - p.2).natAbs ∈ Finset.range (D + 1)) :
    (∑ p ∈ crossingPairs a h J, w p) =
      ∑ n ∈ Finset.range (D + 1), ∑ p ∈ crossingFiber a h J n, w p := by
  symm
  exact Finset.sum_fiberwise_of_maps_to hD w

/-- Reduction of a finite crossing estimate to the explicit distance majorant
`2*min(h,n)*M/n^2`. -/
theorem sum_crossingPairs_le_sum_distanceMajorant {M : ℝ} (hM : 0 ≤ M)
    (a : ℤ) (h : ℕ) (J : Finset ℤ) (D : ℕ) (w : ℤ × ℤ → ℝ)
    (hwbound : ∀ n p, p ∈ crossingFiber a h J n → w p ≤ M / (n : ℝ)^2)
    (hD : ∀ p ∈ crossingPairs a h J, (p.1 - p.2).natAbs ∈ Finset.range (D + 1)) :
    (∑ p ∈ crossingPairs a h J, w p) ≤
      ∑ n ∈ Finset.range (D + 1),
        ((2 * min h n : ℕ) : ℝ) * (M / (n : ℝ)^2) := by
  rw [sum_crossingPairs_eq_sum_fibers a h J D w hD]
  apply Finset.sum_le_sum
  intro n hn
  exact sum_crossingFiber_le hM a h J n w (hwbound n)

end LargestTypicalDegrees.Concentration


namespace LargestTypicalDegrees.Concentration

/-- The distance majorant occurring in the crossing-fiber estimate. -/
noncomputable def distanceMajorant (M : ℝ) (h n : ℕ) : ℝ :=
  ((2 * min h n : ℕ) : ℝ) * (M / (n : ℝ)^2)

lemma distanceMajorant_of_one_le_of_le (M : ℝ) {h n : ℕ} (hn : 1 ≤ n)
    (hnh : n ≤ h) : distanceMajorant M h n = (2 * M) / (n : ℝ) := by
  rw [distanceMajorant, Nat.min_eq_right hnh]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  field_simp

lemma distanceMajorant_of_lt (M : ℝ) {h n : ℕ} (hn : h < n) :
    distanceMajorant M h n = (2 * (h : ℝ) * M) / (n : ℝ)^2 := by
  rw [distanceMajorant, Nat.min_eq_left hn.le]
  push_cast
  ring

lemma harmonic_real_eq_sum_Icc (k : ℕ) :
    (harmonic k : ℝ) = ∑ i ∈ Finset.Icc 1 k, (i : ℝ)⁻¹ := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

/-- Uniform harmonic bound for the distance majorant.  In particular the bound
is independent of the finite ambient cutoff `D`. -/
theorem sum_distanceMajorant_le_harmonic {M : ℝ} (hM : 0 ≤ M) (h D : ℕ) :
    (∑ n ∈ Finset.range (D + 1), distanceMajorant M h n) ≤
      2 * M * (harmonic h : ℝ) + 4 * M := by
  classical
  have hheadset : (Finset.Icc 1 D).filter (fun n => n ≤ h) =
      Finset.Icc 1 (min h D) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have htailset : (Finset.Icc 1 D).filter (fun n => ¬n ≤ h) =
      Finset.Ioc h D := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, not_le]
    omega
  have hsplit : (∑ n ∈ Finset.range (D + 1), distanceMajorant M h n) =
      (∑ n ∈ Finset.Icc 1 (min h D), distanceMajorant M h n) +
        ∑ n ∈ Finset.Ioc h D, distanceMajorant M h n := by
    have hsub : Finset.Icc 1 D ⊆ Finset.range (D + 1) := by
      intro n hn
      simp only [Finset.mem_Icc] at hn
      simp only [Finset.mem_range]
      omega
    have hz : (∑ n ∈ Finset.Icc 1 D, distanceMajorant M h n) =
        ∑ n ∈ Finset.range (D + 1), distanceMajorant M h n := by
      apply Finset.sum_subset hsub
      intro n hn hn'
      have hn0 : n = 0 := by
        simp only [Finset.mem_range] at hn
        simp only [Finset.mem_Icc] at hn'
        omega
      subst n
      simp [distanceMajorant]
    rw [← hz, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 D)
      (fun n => n ≤ h) (fun n => distanceMajorant M h n), hheadset, htailset]
  have hhead : (∑ n ∈ Finset.Icc 1 (min h D), distanceMajorant M h n) ≤
      2 * M * (harmonic h : ℝ) := by
    calc
      (∑ n ∈ Finset.Icc 1 (min h D), distanceMajorant M h n) =
          ∑ n ∈ Finset.Icc 1 (min h D), (2 * M) / (n : ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hn' := Finset.mem_Icc.mp hn
        exact distanceMajorant_of_one_le_of_le M hn'.1 (hn'.2.trans (min_le_left _ _))
      _ = (2 * M) * ∑ n ∈ Finset.Icc 1 (min h D), (n : ℝ)⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        rw [div_eq_mul_inv]
      _ ≤ (2 * M) * ∑ n ∈ Finset.Icc 1 h, (n : ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          have hn' := Finset.mem_Icc.mp hn
          exact Finset.mem_Icc.mpr ⟨hn'.1, hn'.2.trans (min_le_left _ _)⟩
        · intro n hn hn'
          positivity
      _ = 2 * M * (harmonic h : ℝ) := by rw [harmonic_real_eq_sum_Icc]
  have hIoc : Finset.Ioc h D = Finset.Ioo h (D + 1) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ioo]
    omega
  have hsquare : (∑ n ∈ Finset.Ioc h D, ((n : ℝ)^2)⁻¹) ≤
      2 / ((h : ℝ) + 1) := by
    rw [hIoc]
    exact sum_Ioo_inv_sq_le h (D + 1)
  have htail : (∑ n ∈ Finset.Ioc h D, distanceMajorant M h n) ≤ 4 * M := by
    calc
      (∑ n ∈ Finset.Ioc h D, distanceMajorant M h n) =
          ∑ n ∈ Finset.Ioc h D, (2 * (h : ℝ) * M) / (n : ℝ)^2 := by
        apply Finset.sum_congr rfl
        intro n hn
        exact distanceMajorant_of_lt M (Finset.mem_Ioc.mp hn).1
      _ = (2 * (h : ℝ) * M) * ∑ n ∈ Finset.Ioc h D, ((n : ℝ)^2)⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n hn
        rw [div_eq_mul_inv]
      _ ≤ (2 * (h : ℝ) * M) * (2 / ((h : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsquare (by positivity)
      _ ≤ 4 * M := by
        have hpos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
        have heq : (2 * (h : ℝ) * M) * (2 / ((h : ℝ) + 1)) =
            (4 * (h : ℝ) * M) / ((h : ℝ) + 1) := by ring
        rw [heq, div_le_iff₀ hpos]
        nlinarith [mul_nonneg hM (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  rw [hsplit]
  exact add_le_add hhead htail

/-- Explicit logarithmic crossing-majorant bound, uniform in the finite
ambient cutoff. -/
theorem sum_distanceMajorant_le_log {M : ℝ} (hM : 0 ≤ M) (h D : ℕ) :
    (∑ n ∈ Finset.range (D + 1), distanceMajorant M h n) ≤
      2 * M * (3 + Real.log (h + 1)) := by
  have hlog : Real.log (h : ℝ) ≤ Real.log ((h : ℝ) + 1) := by
    by_cases hh : h = 0
    · subst h
      simp
    · apply Real.log_le_log
      · exact_mod_cast Nat.pos_of_ne_zero hh
      · exact_mod_cast Nat.le_succ h
  calc
    (∑ n ∈ Finset.range (D + 1), distanceMajorant M h n) ≤
        2 * M * (harmonic h : ℝ) + 4 * M := sum_distanceMajorant_le_harmonic hM h D
    _ ≤ 2 * M * (1 + Real.log (h : ℝ)) + 4 * M := by
      gcongr
      exact harmonic_le_one_add_log h
    _ = 2 * M * (3 + Real.log (h : ℝ)) := by ring
    _ ≤ 2 * M * (3 + Real.log ((h : ℝ) + 1)) := by gcongr

/-- Logarithmic bound for a finite crossing sum with an inverse-square
majorant. -/
theorem sum_crossingPairs_le_log {M : ℝ} (hM : 0 ≤ M)
    (a : ℤ) (h : ℕ) (J : Finset ℤ) (D : ℕ) (w : ℤ × ℤ → ℝ)
    (hwbound : ∀ n p, p ∈ crossingFiber a h J n → w p ≤ M / (n : ℝ)^2)
    (hD : ∀ p ∈ crossingPairs a h J, (p.1 - p.2).natAbs ∈ Finset.range (D + 1)) :
    (∑ p ∈ crossingPairs a h J, w p) ≤ 2 * M * (3 + Real.log (h + 1)) := by
  calc
    (∑ p ∈ crossingPairs a h J, w p) ≤
        ∑ n ∈ Finset.range (D + 1),
          ((2 * min h n : ℕ) : ℝ) * (M / (n : ℝ)^2) :=
      sum_crossingPairs_le_sum_distanceMajorant hM a h J D w hwbound hD
    _ = ∑ n ∈ Finset.range (D + 1), distanceMajorant M h n := rfl
    _ ≤ 2 * M * (3 + Real.log (h + 1)) := sum_distanceMajorant_le_log hM h D

end LargestTypicalDegrees.Concentration
