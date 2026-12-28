import ReferenceEnergy
import ReferenceAsymptotics

open scoped BigOperators Topology
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees
namespace RandomizedRounding

/-- Error in the explicit Euler--Maclaurin evaluation of the tent sum. -/
noncomputable def tentError (d : ℕ) : ℝ :=
  (∑ h ∈ Icc 1 (d - 1), ((d : ℝ) - (h : ℝ)) * Real.log (h : ℝ)) -
    tentReferenceMain d

theorem abs_tentError_le (d : ℕ) :
    |tentError d| ≤ (5 + Real.log (d + 2)) / 12 := by
  exact abs_tentLogSum_sub_main_le_all d

/-- Size of the difference of two integer sites. -/
def diffSize (z z' : ℤ) : ℕ := (z - z').natAbs

theorem diffSize_le_two_radius (L : BoundedLaw) {z z' : ℤ}
    (hz : z ∈ lawBox L.radius) (hz' : z' ∈ lawBox L.radius) :
    diffSize z z' ≤ 2 * L.radius := by
  have hz0 := mem_lawBox.mp hz
  have hz'0 := mem_lawBox.mp hz'
  have habs : |z - z'| ≤ 2 * (L.radius : ℤ) := by
    rw [abs_le]
    constructor <;> omega
  rw [Int.abs_eq_natAbs] at habs
  exact_mod_cast habs

/-- Evaluate a complete finite lag sum of positive parts as the tent sum. -/
theorem sum_lag_intPos_eq_tent {N d : ℕ} (hd : d ≤ N) :
    (∑ h ∈ Icc (1 : ℤ) (N : ℤ),
        Real.log (h : ℝ) * intPos ((d : ℤ) - h)) =
      ∑ h ∈ Icc 1 (d - 1), ((d : ℝ) - (h : ℝ)) * Real.log (h : ℝ) := by
  have hreindex : (∑ h ∈ Icc (1 : ℤ) (N : ℤ),
        Real.log (h : ℝ) * intPos ((d : ℤ) - h)) =
      ∑ h ∈ Icc 1 N, Real.log (h : ℝ) * intPos ((d : ℤ) - (h : ℤ)) := by
    symm
    apply Finset.sum_bij (s := Icc 1 N) (t := Icc (1 : ℤ) (N : ℤ))
      (fun (h : ℕ) _ => (h : ℤ))
    · intro h hh
      simp only [mem_Icc] at hh ⊢
      exact_mod_cast hh
    · intro a ha b hb hab
      exact_mod_cast hab
    · intro h hh
      simp only [mem_Icc] at hh
      refine ⟨h.toNat, ?_, ?_⟩
      · simp only [mem_Icc]
        have hc : (h.toNat : ℤ) = h := Int.toNat_of_nonneg (by omega)
        constructor <;> omega
      · exact Int.toNat_of_nonneg (by omega)
    · intro h hh
      rfl
  rw [hreindex]
  have hsub : Icc 1 (d - 1) ⊆ Icc 1 N := by
    intro h hh
    simp only [mem_Icc] at hh ⊢
    omega
  calc
    (∑ h ∈ Icc 1 N, Real.log (h : ℝ) * intPos ((d : ℤ) - (h : ℤ))) =
        ∑ h ∈ Icc 1 (d - 1),
          Real.log (h : ℝ) * intPos ((d : ℤ) - (h : ℤ)) := by
      symm
      apply Finset.sum_subset hsub
      intro h hhN hh
      simp only [mem_Icc] at hhN hh
      have hdh : (d : ℤ) - (h : ℤ) ≤ 0 := by
        have : d ≤ h := by omega
        omega
      simp [intPos_of_nonpos hdh]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h hh
      simp only [mem_Icc] at hh
      have hdh : 0 ≤ (d : ℤ) - (h : ℤ) := by
        have : h < d := by omega
        omega
      rw [intPos_of_nonneg hdh]
      push_cast
      ring

theorem pairExpect_sum {α : Type*} (L : BoundedLaw) (s : Finset α)
    (F : α → ℤ → ℤ → ℝ) :
    pairExpect L (fun z z' => ∑ h ∈ s, F h z z') =
      ∑ h ∈ s, pairExpect L (F h) := by
  unfold pairExpect
  simp_rw [Finset.mul_sum]
  calc
    (∑ z ∈ lawBox L.radius, ∑ z' ∈ lawBox L.radius, ∑ h ∈ s,
        L.mass z * L.mass z' * F h z z') =
        ∑ z ∈ lawBox L.radius, ∑ h ∈ s, ∑ z' ∈ lawBox L.radius,
          L.mass z * L.mass z' * F h z z' := by
      apply Finset.sum_congr rfl
      intro z hz
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem pairExpect_const_mul (L : BoundedLaw) (c : ℝ) (F : ℤ → ℤ → ℝ) :
    pairExpect L (fun z z' => c * F z z') = c * pairExpect L F := by
  unfold pairExpect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z' hz'
  ring

/-- Swap the finite lag sum with the independent-pair expectation and apply
the tent evaluation pointwise. -/
theorem sum_lag_pairExpect_eq_tent (L : BoundedLaw) :
    (∑ h ∈ Icc (1 : ℤ) (2 * (L.radius : ℤ)),
        Real.log (h : ℝ) * pairExpect L (fun z z' => intPos (|z - z'| - h))) =
      pairExpect L (fun z z' => tentReferenceMain (diffSize z z') + tentError (diffSize z z')) := by
  simp_rw [← pairExpect_const_mul]
  rw [← pairExpect_sum]
  unfold pairExpect
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro z' hz'
  have hd := diffSize_le_two_radius L hz hz'
  have hcast : |z - z'| = (diffSize z z' : ℤ) := Int.abs_eq_natAbs _
  simp_rw [hcast]
  have hsum : (∑ h ∈ Icc (1 : ℤ) (2 * (L.radius : ℤ)),
        Real.log (h : ℝ) * intPos ((diffSize z z' : ℤ) - h)) =
      ∑ h ∈ Icc 1 (diffSize z z' - 1),
        ((diffSize z z' : ℝ) - (h : ℝ)) * Real.log (h : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (sum_lag_intPos_eq_tent hd)
  rw [hsum]
  unfold tentError
  ring

/-- Remainder in the moment expansion of the finite reference energy. -/
noncomputable def referenceMomentError (L : BoundedLaw) : ℝ :=
  pairExpect L (fun z z' => tentError (diffSize z z'))

/-- Exact moment expansion of the tail-profile reference energy. -/
theorem profileEnergy_tail_eq_moments (L : BoundedLaw) (hsym : Symmetric L) (t : ℝ) :
    profileEnergy (lawBox L.radius) t (profile L) =
      t ^ 2 - 2 * Real.log t * expect L (fun z => (z : ℝ) ^ 2 / 2) +
        pairExpect L (fun z z' => tentReferenceMain (diffSize z z')) +
          referenceMomentError L := by
  rw [profileEnergy_tail L hsym, sum_lag_pairExpect_eq_tent L,
    pairExpect_add]
  unfold referenceMomentError
  ring

theorem pairExpect_const (L : BoundedLaw) (c : ℝ) :
    pairExpect L (fun _ _ => c) = c := by
  have h := pairExpect_mul L (fun _ => 1) (fun _ => c)
  simpa [expect_const] using h

theorem pairExpect_le (L : BoundedLaw) {F G : ℤ → ℤ → ℝ}
    (h : ∀ z ∈ lawBox L.radius, ∀ z' ∈ lawBox L.radius, F z z' ≤ G z z') :
    pairExpect L F ≤ pairExpect L G := by
  unfold pairExpect
  apply Finset.sum_le_sum
  intro z hz
  apply Finset.sum_le_sum
  intro z' hz'
  exact mul_le_mul_of_nonneg_left (h z hz z' hz')
    (mul_nonneg (L.mass_nonneg z) (L.mass_nonneg z'))

/-- The moment error is bounded by the same explicit logarithmic expression,
uniformly over all bounded symmetric integer laws on a fixed box. -/
theorem abs_referenceMomentError_le (L : BoundedLaw) :
    |referenceMomentError L| ≤ (5 + Real.log (2 * (L.radius : ℝ) + 2)) / 12 := by
  let C : ℝ := (5 + Real.log (2 * (L.radius : ℝ) + 2)) / 12
  have hpoint (z z' : ℤ) (hz : z ∈ lawBox L.radius) (hz' : z' ∈ lawBox L.radius) :
      |tentError (diffSize z z')| ≤ C := by
    have hd := diffSize_le_two_radius L hz hz'
    have hlog : Real.log (diffSize z z' + 2) ≤ Real.log (2 * (L.radius : ℝ) + 2) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast (show diffSize z z' + 2 ≤ 2 * L.radius + 2 by omega)
    exact (abs_tentError_le _).trans (by dsimp [C]; linarith)
  have hlo : pairExpect L (fun _ _ => -C) ≤ referenceMomentError L := by
    unfold referenceMomentError
    apply pairExpect_le
    intro z hz z' hz'
    exact neg_le_of_abs_le (hpoint z z' hz hz')
  have hhi : referenceMomentError L ≤ pairExpect L (fun _ _ => C) := by
    unfold referenceMomentError
    apply pairExpect_le
    intro z hz z' hz'
    exact le_of_abs_le (hpoint z z' hz hz')
  rw [pairExpect_const] at hlo hhi
  exact abs_le.mpr ⟨hlo, hhi⟩


/-- First absolute moment of the independent difference. -/
noncomputable def diffAbsMoment (L : BoundedLaw) : ℝ :=
  pairExpect L (fun z z' => |(z - z' : ℤ)|)

/-- Second moment of the independent difference. -/
noncomputable def diffSecondMoment (L : BoundedLaw) : ℝ :=
  pairExpect L (fun z z' => ((z - z' : ℤ) : ℝ) ^ 2)

/-- Logarithmic second moment of the independent difference. -/
noncomputable def diffLogSecondMoment (L : BoundedLaw) : ℝ :=
  pairExpect L (fun z z' => ((z - z' : ℤ) : ℝ) ^ 2 * Real.log |(z - z' : ℤ)|)

theorem diffSecondMoment_eq (L : BoundedLaw) (hsym : Symmetric L) :
    diffSecondMoment L = 2 * expect L (fun z => (z : ℝ) ^ 2) := by
  exact pairExpect_sub_sq L hsym

theorem pairExpect_tentReferenceMain (L : BoundedLaw) :
    pairExpect L (fun z z' => tentReferenceMain (diffSize z z')) =
      (1 / 2 : ℝ) * diffLogSecondMoment L - (3 / 4 : ℝ) * diffSecondMoment L +
        Real.log (2 * Real.pi) / 2 * diffAbsMoment L := by
  unfold diffLogSecondMoment diffSecondMoment diffAbsMoment
  rw [← pairExpect_const_mul, ← pairExpect_const_mul, ← pairExpect_const_mul,
    ← pairExpect_sub, ← pairExpect_add]
  unfold pairExpect
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro z' hz'
  have hcast : ((diffSize z z' : ℕ) : ℝ) = |(z - z' : ℤ)| := by
    have h := congrArg (fun a : ℤ => (a : ℝ)) (Int.natCast_natAbs (z - z'))
    simp [diffSize, Int.cast_abs] at h ⊢
  dsimp [tentReferenceMain]
  rw [hcast, Int.cast_abs, sq_abs]
  ring

/-- The reference energy in the exact moment form used before replacing the
rounded difference `D` by its continuous analogue `D₀`. -/
theorem profileEnergy_tail_eq_standard_moments
    (L : BoundedLaw) (hsym : Symmetric L) (t : ℝ) :
    profileEnergy (lawBox L.radius) t (profile L) =
      t ^ 2 - 2 * Real.log t * expect L (fun z => (z : ℝ) ^ 2 / 2) +
        ((1 / 2 : ℝ) * diffLogSecondMoment L - (3 / 4 : ℝ) * diffSecondMoment L +
          Real.log (2 * Real.pi) / 2 * diffAbsMoment L) + referenceMomentError L := by
  rw [profileEnergy_tail_eq_moments L hsym, pairExpect_tentReferenceMain]

end RandomizedRounding
end LargestTypicalDegrees
