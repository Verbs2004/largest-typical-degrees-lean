/-
Deterministic layer-cake identities for integer tails.

All series here have finite support.  The explicit interval evaluations are
used later to justify an absolutely convergent expectation interchange.
-/
import BesselSquareLaw

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- The strict integer tail indicator, as a real number. -/
def tailIndicator (x i : ℤ) : ℝ := if i < x then 1 else 0

/-- Difference of two strict integer tails. -/
def tailDifference (x y i : ℤ) : ℝ := tailIndicator x i - tailIndicator y i

/-- A real constant supported on an integer interval sums to its cardinality. -/
lemma tsum_const_intInterval (a b : ℤ) (c : ℝ) :
    (∑' i : ℤ, if a ≤ i ∧ i < b then c else 0) = ((b - a).toNat : ℝ) * c := by
  classical
  calc
    (∑' i : ℤ, if a ≤ i ∧ i < b then c else 0) =
        ∑ i ∈ Finset.Ico a b, if a ≤ i ∧ i < b then c else 0 := by
      apply tsum_eq_sum
      intro i hi
      simp only [Finset.mem_Ico, not_and, not_lt] at hi
      by_cases hai : a ≤ i
      · simp [hai, hi hai]
      · simp [hai]
    _ = ∑ _i ∈ Finset.Ico a b, c := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_Ico] at hi
      simp [hi]
    _ = ((b - a).toNat : ℝ) * c := by
      simp [Int.card_Ico]

/-- Absolute layer-cake mass between two integer tails. -/
theorem tsum_abs_tailDifference (x y : ℤ) :
    (∑' i : ℤ, |tailDifference x y i|) = |(x : ℝ) - (y : ℝ)| := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hpoint (i : ℤ) : |tailDifference x y i| =
        if x ≤ i ∧ i < y then 1 else 0 := by
      by_cases hix : i < x <;> by_cases hiy : i < y <;>
        simp [tailDifference, tailIndicator, hix, hiy] <;> omega
    rw [show (∑' i : ℤ, |tailDifference x y i|) =
      ∑' i : ℤ, if x ≤ i ∧ i < y then 1 else 0 from tsum_congr hpoint]
    rw [tsum_const_intInterval]
    have hxyR : (x : ℝ) < (y : ℝ) := by exact_mod_cast hxy
    rw [abs_of_neg (sub_neg.mpr hxyR)]
    have hn : 0 ≤ y - x := by omega
    rw [show ((y - x).toNat : ℝ) = (y : ℝ) - (x : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg hn]
    ring
  · simp [tailDifference, tailIndicator]
  · have hpoint (i : ℤ) : |tailDifference x y i| =
        if y ≤ i ∧ i < x then 1 else 0 := by
      by_cases hix : i < x <;> by_cases hiy : i < y <;>
        simp [tailDifference, tailIndicator, hix, hiy] <;> omega
    rw [show (∑' i : ℤ, |tailDifference x y i|) =
      ∑' i : ℤ, if y ≤ i ∧ i < x then 1 else 0 from tsum_congr hpoint]
    rw [tsum_const_intInterval]
    have hyxR : (y : ℝ) < (x : ℝ) := by exact_mod_cast hyx
    rw [abs_of_pos (sub_pos.mpr hyxR)]
    have hn : 0 ≤ x - y := by omega
    rw [show ((x - y).toNat : ℝ) = (x : ℝ) - (y : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg hn]
    ring

/-- Truncated signed layer-cake identity below `j`. -/
theorem tsum_tailDifference (x y j : ℤ) :
    (∑' i : ℤ, if i < j then tailDifference x y i else 0) =
      max ((j : ℝ) - (y : ℝ)) 0 - max ((j : ℝ) - (x : ℝ)) 0 := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · by_cases hjx : j ≤ x
    · have hzero (i : ℤ) : (if i < j then tailDifference x y i else 0) = 0 := by
        by_cases hij : i < j
        · have hix : i < x := lt_of_lt_of_le hij hjx
          have hiy : i < y := hix.trans hxy
          simp [tailDifference, tailIndicator, hij, hix, hiy]
        · simp [hij]
      rw [show (∑' i : ℤ, if i < j then tailDifference x y i else 0) =
        ∑' _i : ℤ, (0 : ℝ) from tsum_congr hzero, tsum_zero]
      have hjxR : (j : ℝ) ≤ (x : ℝ) := by exact_mod_cast hjx
      have hjyR : (j : ℝ) ≤ (y : ℝ) := hjxR.trans (by exact_mod_cast hxy.le)
      rw [max_eq_right (sub_nonpos.mpr hjyR), max_eq_right (sub_nonpos.mpr hjxR)]
      ring
    · have hxj : x < j := lt_of_not_ge hjx
      by_cases hjy : j ≤ y
      · have hpoint (i : ℤ) : (if i < j then tailDifference x y i else 0) =
            if x ≤ i ∧ i < j then -1 else 0 := by
          by_cases hix : i < x <;> by_cases hiy : i < y <;> by_cases hij : i < j <;>
            simp [tailDifference, tailIndicator, hix, hiy, hij] <;> omega
        rw [show (∑' i : ℤ, if i < j then tailDifference x y i else 0) =
          ∑' i : ℤ, if x ≤ i ∧ i < j then -1 else 0 from tsum_congr hpoint]
        rw [tsum_const_intInterval]
        have hxjR : (x : ℝ) < (j : ℝ) := by exact_mod_cast hxj
        have hjyR : (j : ℝ) ≤ (y : ℝ) := by exact_mod_cast hjy
        rw [max_eq_right (sub_nonpos.mpr hjyR), max_eq_left (sub_nonneg.mpr hxjR.le)]
        have hn : 0 ≤ j - x := by omega
        rw [show ((j - x).toNat : ℝ) = (j : ℝ) - (x : ℝ) by
          exact_mod_cast Int.toNat_of_nonneg hn]
        ring
      · have hyj : y < j := lt_of_not_ge hjy
        have hpoint (i : ℤ) : (if i < j then tailDifference x y i else 0) =
            if x ≤ i ∧ i < y then -1 else 0 := by
          by_cases hix : i < x <;> by_cases hiy : i < y <;> by_cases hij : i < j <;>
            simp [tailDifference, tailIndicator, hix, hiy, hij] <;> omega
        rw [show (∑' i : ℤ, if i < j then tailDifference x y i else 0) =
          ∑' i : ℤ, if x ≤ i ∧ i < y then -1 else 0 from tsum_congr hpoint]
        rw [tsum_const_intInterval]
        have hxjR : (x : ℝ) < (j : ℝ) := by exact_mod_cast hxj
        have hyjR : (y : ℝ) < (j : ℝ) := by exact_mod_cast hyj
        rw [max_eq_left (sub_nonneg.mpr hyjR.le), max_eq_left (sub_nonneg.mpr hxjR.le)]
        have hn : 0 ≤ y - x := by omega
        rw [show ((y - x).toNat : ℝ) = (y : ℝ) - (x : ℝ) by
          exact_mod_cast Int.toNat_of_nonneg hn]
        ring
  · simp [tailDifference, tailIndicator]
  · by_cases hjy : j ≤ y
    · have hzero (i : ℤ) : (if i < j then tailDifference x y i else 0) = 0 := by
        by_cases hij : i < j
        · have hiy : i < y := lt_of_lt_of_le hij hjy
          have hix : i < x := hiy.trans hyx
          simp [tailDifference, tailIndicator, hij, hix, hiy]
        · simp [hij]
      rw [show (∑' i : ℤ, if i < j then tailDifference x y i else 0) =
        ∑' _i : ℤ, (0 : ℝ) from tsum_congr hzero, tsum_zero]
      have hjyR : (j : ℝ) ≤ (y : ℝ) := by exact_mod_cast hjy
      have hjxR : (j : ℝ) ≤ (x : ℝ) := hjyR.trans (by exact_mod_cast hyx.le)
      rw [max_eq_right (sub_nonpos.mpr hjyR), max_eq_right (sub_nonpos.mpr hjxR)]
      ring
    · have hyj : y < j := lt_of_not_ge hjy
      by_cases hjx : j ≤ x
      · have hpoint (i : ℤ) : (if i < j then tailDifference x y i else 0) =
            if y ≤ i ∧ i < j then 1 else 0 := by
          by_cases hix : i < x <;> by_cases hiy : i < y <;> by_cases hij : i < j <;>
            simp [tailDifference, tailIndicator, hix, hiy, hij] <;> omega
        rw [show (∑' i : ℤ, if i < j then tailDifference x y i else 0) =
          ∑' i : ℤ, if y ≤ i ∧ i < j then 1 else 0 from tsum_congr hpoint]
        rw [tsum_const_intInterval]
        have hyjR : (y : ℝ) < (j : ℝ) := by exact_mod_cast hyj
        have hjxR : (j : ℝ) ≤ (x : ℝ) := by exact_mod_cast hjx
        rw [max_eq_left (sub_nonneg.mpr hyjR.le), max_eq_right (sub_nonpos.mpr hjxR)]
        have hn : 0 ≤ j - y := by omega
        rw [show ((j - y).toNat : ℝ) = (j : ℝ) - (y : ℝ) by
          exact_mod_cast Int.toNat_of_nonneg hn]
        ring
      · have hxj : x < j := lt_of_not_ge hjx
        have hpoint (i : ℤ) : (if i < j then tailDifference x y i else 0) =
            if y ≤ i ∧ i < x then 1 else 0 := by
          by_cases hix : i < x <;> by_cases hiy : i < y <;> by_cases hij : i < j <;>
            simp [tailDifference, tailIndicator, hix, hiy, hij] <;> omega
        rw [show (∑' i : ℤ, if i < j then tailDifference x y i else 0) =
          ∑' i : ℤ, if y ≤ i ∧ i < x then 1 else 0 from tsum_congr hpoint]
        rw [tsum_const_intInterval]
        have hyjR : (y : ℝ) < (j : ℝ) := by exact_mod_cast hyj
        have hxjR : (x : ℝ) < (j : ℝ) := by exact_mod_cast hxj
        rw [max_eq_left (sub_nonneg.mpr hyjR.le), max_eq_left (sub_nonneg.mpr hxjR.le)]
        have hn : 0 ≤ x - y := by omega
        rw [show ((x - y).toNat : ℝ) = (x : ℝ) - (y : ℝ) by
          exact_mod_cast Int.toNat_of_nonneg hn]
        ring

/-- Every tail difference is supported between its two thresholds. -/
lemma finite_support_tailDifference (x y : ℤ) :
    Function.HasFiniteSupport (tailDifference x y) := by
  apply (Finset.Ico (min x y) (max x y)).finite_toSet.subset
  intro i hi
  simp only [Function.mem_support, ne_eq] at hi
  simp only [Finset.mem_coe, Finset.mem_Ico]
  by_contra hnot
  apply hi
  by_cases hiLo : i < min x y
  · have hix : i < x := hiLo.trans_le (min_le_left _ _)
    have hiy : i < y := hiLo.trans_le (min_le_right _ _)
    simp [tailDifference, tailIndicator, hix, hiy]
  · have hiMin : min x y ≤ i := le_of_not_gt hiLo
    have hiMax : max x y ≤ i := by
      by_contra hn
      exact hnot ⟨hiMin, lt_of_not_ge hn⟩
    have hnx : ¬ i < x := not_lt.mpr ((le_max_left _ _).trans hiMax)
    have hny : ¬ i < y := not_lt.mpr ((le_max_right _ _).trans hiMax)
    simp [tailDifference, tailIndicator, hnx, hny]

/-- The untruncated tail difference is summable. -/
lemma summable_tailDifference (x y : ℤ) : Summable (tailDifference x y) :=
  summable_of_finite_support (finite_support_tailDifference x y)

/-- Its absolute value is summable as well. -/
lemma summable_abs_tailDifference (x y : ℤ) :
    Summable (fun i => |tailDifference x y i|) := by
  apply summable_of_finite_support
  apply (finite_support_tailDifference x y).subset
  intro i hi
  simp only [Function.mem_support, ne_eq] at hi ⊢
  exact fun h => hi (abs_eq_zero.mpr h)

/-- Every truncation of a tail difference is summable. -/
lemma summable_truncated_tailDifference (x y j : ℤ) :
    Summable (fun i => if i < j then tailDifference x y i else 0) := by
  apply summable_of_finite_support
  apply (finite_support_tailDifference x y).subset
  intro i hi
  simp only [Function.mem_support, ne_eq] at hi ⊢
  by_cases hij : i < j
  · simpa [hij] using hi
  · simp [hij] at hi

end LargestTypicalDegrees
