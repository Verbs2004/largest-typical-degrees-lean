/-
The opposite multiplication order of the bilateral BOO resolvent identity.
-/
import BooSquareSummability

noncomputable section

open scoped BigOperators Matrix Topology Nat
open Finset Filter

namespace LargestTypicalDegrees

/-- The sign separating nonnegative and negative integer sites. -/
noncomputable def booSiteSign (i : ℤ) : ℝ := if 0 ≤ i then 1 else -1

lemma booSiteSign_sq (i : ℤ) : booSiteSign i ^ 2 = 1 := by
  by_cases hi : 0 ≤ i <;> simp [booSiteSign, hi]

/-- Transposition of BOO's correlation kernel is conjugation by the site sign. -/
lemma booCorrelationSite_comm_sign (t : ℝ) (i j : ℤ) :
    booCorrelationSite t j i = booSiteSign i * booSiteSign j * booCorrelationSite t i j := by
  by_cases hij : i = j
  · subst j
    by_cases hi : 0 ≤ i <;> simp [booCorrelationSite, booSiteSign, hi]
  · simp only [booCorrelationSite, hij, Ne.symm hij, if_false]
    rw [besselProjection_comm]
    by_cases hi : 0 ≤ i <;> by_cases hj : 0 ≤ j <;>
      simp [booSiteSign, hi, hj, mul_comm, mul_left_comm, mul_assoc]

/-- Site signs multiply to `-1` on the support of BOO's `L` kernel. -/
lemma booLSite_sign_mul (t : ℝ) (i j : ℤ) :
    booSiteSign i * booSiteSign j * booLSite t i j = -booLSite t i j := by
  cases i with
  | ofNat a =>
      cases j with
      | ofNat b =>
          change booSiteSign (a : ℤ) * booSiteSign (b : ℤ) * booLSite t (a : ℤ) (b : ℤ) = _
          simp [booLSite_eq_zero_of_nonneg_ofNat (Int.natCast_nonneg a) b, booSiteSign]
      | negSucc b => simp [booSiteSign]
  | negSucc a =>
      cases j with
      | ofNat b => simp [booSiteSign]
      | negSucc b =>
          change booSiteSign (Int.negSucc a) * booSiteSign (Int.negSucc b) *
            booLSite t (Int.negSucc a) (Int.negSucc b) = _
          simp [booLSite_negSucc_negSucc, booSiteSign]

/-- **The BOO resolvent identity with `L` on the left.** -/
theorem booCorrelation_add_booL_mul_sub_booL (t : ℝ) (i j : ℤ) :
    booCorrelationSite t i j +
        (∑' k : ℤ, booLSite t i k * booCorrelationSite t k j) - booLSite t i j = 0 := by
  have hzero := booCorrelation_add_mul_booL_sub_booL t j i
  have hfirst : booCorrelationSite t i j =
      booSiteSign i * booSiteSign j * booCorrelationSite t j i := by
    rw [booCorrelationSite_comm_sign]
    ring_nf
  have hsecond : (∑' k : ℤ, booLSite t i k * booCorrelationSite t k j) =
      booSiteSign i * booSiteSign j *
        (∑' k : ℤ, booCorrelationSite t j k * booLSite t k i) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    have hsign := booLSite_sign_mul t i k
    calc
      booLSite t i k * booCorrelationSite t k j =
          -(booSiteSign i * booSiteSign k * booLSite t i k) *
            booCorrelationSite t k j := by rw [hsign]; ring
      _ = -(booSiteSign i * booSiteSign k) *
            (booLSite t i k * booCorrelationSite t k j) := by ring
      _ = booSiteSign i * booSiteSign j *
          (booCorrelationSite t j k * booLSite t k i) := by
        rw [booCorrelationSite_comm_sign, booLSite_skew]
        have hk := booSiteSign_sq k
        ring_nf
        rw [hk]
        ring
  have hthird : booLSite t i j =
      booSiteSign i * booSiteSign j * booLSite t j i := by
    rw [booLSite_skew, mul_comm (booSiteSign i) (booSiteSign j)]
    exact (booLSite_sign_mul t j i).symm
  calc
    booCorrelationSite t i j +
        (∑' k : ℤ, booLSite t i k * booCorrelationSite t k j) - booLSite t i j =
      booSiteSign i * booSiteSign j * booCorrelationSite t j i +
        booSiteSign i * booSiteSign j *
          (∑' k : ℤ, booCorrelationSite t j k * booLSite t k i) -
        booSiteSign i * booSiteSign j * booLSite t j i := by rw [hfirst, hsecond, hthird]
    _ = booSiteSign i * booSiteSign j *
        (booCorrelationSite t j i +
          (∑' k : ℤ, booCorrelationSite t j k * booLSite t k i) - booLSite t j i) := by ring
    _ = 0 := by rw [hzero]; ring

end LargestTypicalDegrees
