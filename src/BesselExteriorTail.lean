/-
Off-diagonal row sums and explicit far-tail control for the BOO kernel.
-/
import BesselFinitePerturbation
import BesselContour
import BesselCharge

set_option maxHeartbeats 800000

open scoped BigOperators Topology Nat Real
open Finset Filter

namespace LargestTypicalDegrees

open LargestTypicalDegrees.PlancherelMaya

/-- Off-diagonal squared row sums are bounded by the one-site defect. -/
theorem sum_besselProjectionX_sq_le_defect (x : ℝ) (i : ℤ) (s : Finset ℤ)
    (hi : i ∉ s) :
    (∑ j ∈ s, besselProjectionX i j x ^ 2) ≤ besselDefectProbability x i := by
  have hs := sum_rowTerm_le x i (s ∪ {i})
  have hd : Disjoint s {i} := Finset.disjoint_singleton_right.mpr hi
  rw [Finset.sum_union hd] at hs
  simp only [Finset.sum_singleton, rowTerm_eq_sq] at hs
  have hs' : (∑ j ∈ s, besselProjectionX i j x ^ 2) +
      besselProjectionX i i x ^ 2 ≤ besselProjectionX i i x := by
    simpa only [rowTerm_eq_sq] using hs
  have hm := besselProjectionX_diag_mem_Icc' i x
  have hdef : besselProjectionX i i x - besselProjectionX i i x ^ 2 ≤
      besselDefectProbability x i := by
    by_cases hi0 : i < 0
    · simp only [besselDefectProbability, if_pos hi0]
      nlinarith [sq_nonneg (1 - besselProjectionX i i x)]
    · simp only [besselDefectProbability, if_neg hi0]
      nlinarith [sq_nonneg (besselProjectionX i i x)]
  have hsum : (∑ j ∈ s, besselProjectionX i j x ^ 2) ≤
      besselProjectionX i i x - besselProjectionX i i x ^ 2 := by
    linarith
  exact hsum.trans hdef

/-- The same row bound for the `t`-normalized projection. -/
theorem sum_besselProjection_sq_le_defect (i : ℤ) (t : ℝ) (s : Finset ℤ)
    (hi : i ∉ s) :
    (∑ j ∈ s, besselProjection i j t ^ 2) ≤
      besselDefectProbability (2 * t) i := by
  have h := sum_besselProjectionX_sq_le_defect (2 * t) i s hi
  simpa only [← besselProjectionX_eq, show 2 * t / 2 = t by ring] using h

/-- Explicit shifted positive diagonal bound inherited from the far Bessel
square tail.  The factor `exp (-n/2)` makes the bound summable in `n`. -/
theorem besselProjectionX_nat_add_diag_le_far (N n : ℕ) {t : ℝ}
    (ht : 0 < t) (hN : 4 * t ≤ (N : ℝ)) :
    besselProjectionX ((N + n : ℕ) : ℤ) ((N + n : ℕ) : ℤ) (2 * t) ≤
      Real.exp (-(((N + n : ℕ) : ℝ) - 2 * t) / 2) *
        (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
  let M : ℕ := N + n
  let f : ℕ → ℝ := fun k => ‖besselJ (M + k) (2 * t)‖ ^ 2
  have hM : 4 * t ≤ (M : ℝ) := by
    dsimp [M]
    push_cast
    have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  have hf : Summable f := summable_besselJ_sq_shift_far M ht hM
  have hfull := tsum_besselJ_sq_shift_far_le M ht hM
  have hsplit := hf.sum_add_tsum_nat_add 1
  have htail : (∑' a : ℕ, f (a + 1)) ≤ ∑' k, f k := by
    have h0 : 0 ≤ f 0 := by dsimp [f]; positivity
    simp only [Finset.range_one, Finset.sum_singleton] at hsplit
    linarith
  have hdiag : besselProjectionX ((N + n : ℕ) : ℤ) ((N + n : ℕ) : ℤ) (2 * t) =
      ∑' a : ℕ, f (a + 1) := by
    unfold besselProjectionX besselTail f
    apply tsum_congr
    intro a
    have hi : ((N + n : ℕ) : ℤ) + ((a + 1 : ℕ) : ℤ) =
        ((M + (a + 1) : ℕ) : ℤ) := by
      dsimp [M]
    rw [hi]
    simp only [← Int.ofNat_eq_natCast, besselJZ_ofNat, Real.norm_eq_abs, pow_two]
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
  rw [hdiag]
  exact htail.trans hfull

/-- Negative-site defects have the same shifted far-tail bound. -/
theorem one_sub_besselProjectionX_neg_add_one_le_far (N n : ℕ) {t : ℝ}
    (ht : 0 < t) (hN : 4 * t ≤ (N : ℝ)) :
    1 - besselProjectionX (-((N + n + 1 : ℕ) : ℤ))
      (-((N + n + 1 : ℕ) : ℤ)) (2 * t) ≤
      Real.exp (-(((N + n : ℕ) : ℝ) - 2 * t) / 2) *
        (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := by
  have hi : -((N + n + 1 : ℕ) : ℤ) = Int.negSucc (N + n) := by
    simp only [Int.negSucc_eq]
    push_cast
    ring
  rw [hi, one_sub_besselProjectionX_negSucc]
  exact besselProjectionX_nat_add_diag_le_far N n ht hN

/-- Geometric constant in the far exterior tail. -/
noncomputable def farTailGeom : ℝ := (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹

lemma farTailGeom_pos : 0 < farTailGeom := by
  have he : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  unfold farTailGeom
  positivity

/-- The exponential prefactor at order `N`. -/
noncomputable def farTailBase (N : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-((N : ℝ) - 2 * t) / 2)

lemma farTailBase_le_one (N : ℕ) {t : ℝ} (ht : 0 < t) (hN : 4 * t ≤ (N : ℝ)) :
    farTailBase N t ≤ 1 := by
  unfold farTailBase
  apply Real.exp_le_one_iff.mpr
  linarith

lemma besselProjectionX_nat_add_diag_le_majorant (N n : ℕ) {t : ℝ}
    (ht : 0 < t) (hN : 4 * t ≤ (N : ℝ)) :
    besselProjectionX ((N + n : ℕ) : ℤ) ((N + n : ℕ) : ℤ) (2 * t) ≤
      farTailBase N t * farTailGeom * Real.exp (-(n : ℝ) / 2) := by
  have h := besselProjectionX_nat_add_diag_le_far N n ht hN
  apply h.trans_eq
  unfold farTailBase farTailGeom
  rw [show ((N + n : ℕ) : ℝ) = (N : ℝ) + (n : ℝ) by push_cast; rfl]
  rw [show -(((N : ℝ) + (n : ℝ)) - 2 * t) / 2 =
    -((N : ℝ) - 2 * t) / 2 + -(n : ℝ) / 2 by ring, Real.exp_add]
  ring

lemma one_sub_besselProjectionX_neg_add_one_le_majorant (N n : ℕ) {t : ℝ}
    (ht : 0 < t) (hN : 4 * t ≤ (N : ℝ)) :
    1 - besselProjectionX (-((N + n + 1 : ℕ) : ℤ))
      (-((N + n + 1 : ℕ) : ℤ)) (2 * t) ≤
      farTailBase N t * farTailGeom * Real.exp (-(n : ℝ) / 2) := by
  have h := one_sub_besselProjectionX_neg_add_one_le_far N n ht hN
  apply h.trans_eq
  unfold farTailBase farTailGeom
  rw [show ((N + n : ℕ) : ℝ) = (N : ℝ) + (n : ℝ) by push_cast; rfl]
  rw [show -(((N : ℝ) + (n : ℝ)) - 2 * t) / 2 =
    -((N : ℝ) - 2 * t) / 2 + -(n : ℝ) / 2 by ring, Real.exp_add]
  ring

lemma summable_farTail_majorant (N : ℕ) (t : ℝ) :
    Summable (fun n : ℕ => farTailBase N t * farTailGeom * Real.exp (-(n : ℝ) / 2)) := by
  have hs : Summable (fun n : ℕ => Real.exp (-(n : ℝ) / 2)) := by
    have h := Real.summable_exp_nat_mul_iff.mpr (show (-(1 / 2 : ℝ)) < 0 by norm_num)
    apply h.congr
    intro n
    congr 1
    ring
  exact hs.mul_left _

lemma tsum_farTail_majorant (N : ℕ) (t : ℝ) :
    (∑' n : ℕ, farTailBase N t * farTailGeom * Real.exp (-(n : ℝ) / 2)) =
      farTailBase N t * farTailGeom * farTailGeom := by
  rw [tsum_mul_left]
  congr 1
  have heq : (fun n : ℕ => Real.exp (-(n : ℝ) / 2)) =
      (fun n : ℕ => (Real.exp (-(1 / 2 : ℝ))) ^ n) := by
    funext n
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [heq, tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by norm_num))]
  rfl

lemma summable_farPositiveDefect (N : ℕ) {t : ℝ} (ht : 0 < t)
    (hN : 4 * t ≤ (N : ℝ)) :
    Summable (fun n : ℕ =>
      besselProjectionX ((N + n : ℕ) : ℤ) ((N + n : ℕ) : ℤ) (2 * t)) := by
  apply Summable.of_nonneg_of_le
    (g := fun n : ℕ =>
      besselProjectionX ((N + n : ℕ) : ℤ) ((N + n : ℕ) : ℤ) (2 * t))
    (f := fun n : ℕ => farTailBase N t * farTailGeom * Real.exp (-(n : ℝ) / 2))
  · intro n
    exact (besselProjectionX_diag_mem_Icc' _ _).1
  · intro n
    exact besselProjectionX_nat_add_diag_le_majorant N n ht hN
  · exact summable_farTail_majorant N t

lemma summable_farNegativeDefect (N : ℕ) {t : ℝ} (ht : 0 < t)
    (hN : 4 * t ≤ (N : ℝ)) :
    Summable (fun n : ℕ => 1 - besselProjectionX (-((N + n + 1 : ℕ) : ℤ))
      (-((N + n + 1 : ℕ) : ℤ)) (2 * t)) := by
  apply Summable.of_nonneg_of_le
    (g := fun n : ℕ => 1 - besselProjectionX (-((N + n + 1 : ℕ) : ℤ))
      (-((N + n + 1 : ℕ) : ℤ)) (2 * t))
    (f := fun n : ℕ => farTailBase N t * farTailGeom * Real.exp (-(n : ℝ) / 2))
  · intro n
    exact sub_nonneg.mpr (besselProjectionX_diag_mem_Icc' _ _).2
  · intro n
    exact one_sub_besselProjectionX_neg_add_one_le_majorant N n ht hN
  · exact summable_farTail_majorant N t

lemma tsum_farPositiveDefect_le (N : ℕ) {t : ℝ} (ht : 0 < t)
    (hN : 4 * t ≤ (N : ℝ)) :
    (∑' n : ℕ, besselProjectionX ((N + n : ℕ) : ℤ) ((N + n : ℕ) : ℤ) (2 * t)) ≤
      farTailBase N t * farTailGeom * farTailGeom := by
  have h := Summable.tsum_le_tsum
    (fun n => besselProjectionX_nat_add_diag_le_majorant N n ht hN)
    (summable_farPositiveDefect N ht hN) (summable_farTail_majorant N t)
  rwa [tsum_farTail_majorant] at h

lemma tsum_farNegativeDefect_le (N : ℕ) {t : ℝ} (ht : 0 < t)
    (hN : 4 * t ≤ (N : ℝ)) :
    (∑' n : ℕ, (1 - besselProjectionX (-((N + n + 1 : ℕ) : ℤ))
      (-((N + n + 1 : ℕ) : ℤ)) (2 * t))) ≤
      farTailBase N t * farTailGeom * farTailGeom := by
  have h := Summable.tsum_le_tsum
    (fun n => one_sub_besselProjectionX_neg_add_one_le_majorant N n ht hN)
    (summable_farNegativeDefect N ht hN) (summable_farTail_majorant N t)
  rwa [tsum_farTail_majorant] at h

/-- Finite positive far-tail sum. -/
theorem sum_farPositiveDefect_le (N : ℕ) {t : ℝ} (ht : 0 < t)
    (hN : 4 * t ≤ (N : ℝ)) (A : Finset ℤ)
    (hA : ∀ i ∈ A, (N : ℤ) ≤ i) :
    (∑ i ∈ A, besselProjectionX i i (2 * t)) ≤
      farTailBase N t * farTailGeom * farTailGeom := by
  let n : ℤ → ℕ := fun i => (i - (N : ℤ)).toNat
  have hn (i : ℤ) (hi : i ∈ A) : ((N + n i : ℕ) : ℤ) = i := by
    dsimp [n]
    have hi' := hA i hi
    rw [Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  have hinj : Set.InjOn n A := by
    intro i hi j hj hij
    have hi' := hn i hi
    have hj' := hn j hj
    rw [← hi', ← hj', hij]
  let F : ℕ → ℝ := fun k => besselProjectionX ((N + k : ℕ) : ℤ) ((N + k : ℕ) : ℤ) (2 * t)
  have hF : Summable F := summable_farPositiveDefect N ht hN
  have hbound := tsum_farPositiveDefect_le N ht hN
  calc
    (∑ i ∈ A, besselProjectionX i i (2 * t)) = ∑ i ∈ A, F (n i) := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [F]
      simpa only [Nat.cast_add] using
        congrArg (fun z : ℤ => besselProjectionX z z (2 * t)) (hn i hi).symm
    _ = ∑ k ∈ A.image n, F k := (Finset.sum_image hinj).symm
    _ ≤ ∑' k, F k := hF.sum_le_tsum (A.image n) (fun k _ =>
      (besselProjectionX_diag_mem_Icc' _ _).1)
    _ ≤ farTailBase N t * farTailGeom * farTailGeom := hbound

/-- Finite negative far-tail sum. -/
theorem sum_farNegativeDefect_le (N : ℕ) {t : ℝ} (ht : 0 < t)
    (hN : 4 * t ≤ (N : ℝ)) (A : Finset ℤ)
    (hA : ∀ i ∈ A, i < -(N : ℤ)) :
    (∑ i ∈ A, (1 - besselProjectionX i i (2 * t))) ≤
      farTailBase N t * farTailGeom * farTailGeom := by
  let n : ℤ → ℕ := fun i => (-(N : ℤ) - 1 - i).toNat
  have hn (i : ℤ) (hi : i ∈ A) : -((N + n i + 1 : ℕ) : ℤ) = i := by
    dsimp [n]
    have hi' := hA i hi
    have hnonneg : 0 ≤ -(N : ℤ) - 1 - i := by omega
    rw [Int.toNat_of_nonneg hnonneg]
    push_cast
    ring
  have hinj : Set.InjOn n A := by
    intro i hi j hj hij
    have hi' := hn i hi
    have hj' := hn j hj
    rw [← hi', ← hj', hij]
  let F : ℕ → ℝ := fun k => 1 - besselProjectionX (-((N + k + 1 : ℕ) : ℤ))
    (-((N + k + 1 : ℕ) : ℤ)) (2 * t)
  have hF : Summable F := summable_farNegativeDefect N ht hN
  have hbound := tsum_farNegativeDefect_le N ht hN
  calc
    (∑ i ∈ A, (1 - besselProjectionX i i (2 * t))) = ∑ i ∈ A, F (n i) := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [F]
      simpa only [Nat.cast_add, Nat.cast_one] using
        congrArg (fun z : ℤ => 1 - besselProjectionX z z (2 * t)) (hn i hi).symm
    _ = ∑ k ∈ A.image n, F k := (Finset.sum_image hinj).symm
    _ ≤ ∑' k, F k := hF.sum_le_tsum (A.image n) (fun k _ =>
      sub_nonneg.mpr (besselProjectionX_diag_mem_Icc' _ _).2)
    _ ≤ farTailBase N t * farTailGeom * farTailGeom := hbound

end LargestTypicalDegrees
