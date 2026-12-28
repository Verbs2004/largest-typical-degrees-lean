import ArcsineProfile
import RandomizedRounding

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees
namespace RandomizedRounding

theorem sum_profile_lag_int (L : BoundedLaw) (hsym : Symmetric L)
    {h : ℤ} (hh : 0 ≤ h) :
    ∑ j ∈ lawBox L.radius, profile L (j + h) * (1 - profile L j) =
      (1 / 2 : ℝ) * pairExpect L (fun z z' => intPos (|z - z'| - h)) := by
  have hc : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hh
  have h' := sum_profile_lag L hsym h.toNat
  rw [hc] at h'
  exact h'

theorem logDist_add_int (j h : ℤ) (hh : 0 < h) :
    logDist (j + h) j = Real.log (h : ℝ) := by
  unfold logDist
  have heq : ((j + h : ℤ) : ℝ) - (j : ℝ) = (h : ℝ) := by
    push_cast
    ring
  rw [heq, abs_of_pos (by exact_mod_cast hh)]

/-- Reindex the complete particle--hole interaction by positive lag.  Terms
whose particle endpoint leaves the box vanish by the tail support bound. -/
theorem lowerInteraction_profile_eq_lag (L : BoundedLaw) :
    lowerInteraction (lawBox L.radius)
        (fun i j => profile L i * (1 - profile L j) * logDist i j) =
      ∑ h ∈ Icc (1 : ℤ) (2 * (L.radius : ℤ)), ∑ j ∈ lawBox L.radius,
        profile L (j + h) * (1 - profile L j) * Real.log (h : ℝ) := by
  classical
  let N := L.radius
  let B := lawBox N
  let K : Finset ℤ := Icc 1 (2 * (N : ℤ))
  let S := (B ×ˢ B).filter (fun p : ℤ × ℤ => p.2 < p.1)
  let T := (K ×ˢ B).filter (fun p : ℤ × ℤ => p.2 + p.1 ∈ B)
  have hsource : lowerInteraction B
        (fun i j => profile L i * (1 - profile L j) * logDist i j) =
      ∑ p ∈ S, profile L p.1 * (1 - profile L p.2) * logDist p.1 p.2 := by
    simp [lowerInteraction, S, Finset.sum_filter, Finset.sum_product]
  calc
    lowerInteraction (lawBox L.radius)
        (fun i j => profile L i * (1 - profile L j) * logDist i j) =
        ∑ p ∈ S, profile L p.1 * (1 - profile L p.2) * logDist p.1 p.2 := hsource
    _ = ∑ q ∈ T, profile L (q.2 + q.1) * (1 - profile L q.2) *
          Real.log (q.1 : ℝ) := by
      apply Finset.sum_bij (fun p _ => (p.1 - p.2, p.2))
      · intro p hp
        have hp' := mem_filter.mp hp
        have hpb := mem_product.mp hp'.1
        have hi := mem_lawBox.mp hpb.1
        have hj := mem_lawBox.mp hpb.2
        apply mem_filter.mpr
        constructor
        · apply mem_product.mpr
          exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hpb.2⟩
        · dsimp
          convert hpb.1 using 1
          ring
      · intro p hp q hq hpq
        have hp' := mem_filter.mp hp
        have hq' := mem_filter.mp hq
        have hsecond0 := congrArg (fun r : ℤ × ℤ => r.2) hpq
        have hfirst0 := congrArg (fun r : ℤ × ℤ => r.1) hpq
        have hsecond : p.2 = q.2 := hsecond0
        have hfirst : p.1 - p.2 = q.1 - q.2 := hfirst0
        apply Prod.ext
        · omega
        · exact hsecond
      · intro q hq
        have hq' := mem_filter.mp hq
        have hqb := mem_product.mp hq'.1
        have hk := mem_Icc.mp hqb.1
        refine ⟨(q.2 + q.1, q.2), ?_, ?_⟩
        · apply mem_filter.mpr
          constructor
          · exact mem_product.mpr ⟨hq'.2, hqb.2⟩
          · dsimp
            omega
        · apply Prod.ext <;> simp
      · intro p hp
        have hp' := mem_filter.mp hp
        have hpb := mem_product.mp hp'.1
        have hi := mem_lawBox.mp hpb.1
        have hj := mem_lawBox.mp hpb.2
        have hi_eq : p.1 = p.2 + (p.1 - p.2) := by ring
        dsimp
        conv_lhs => rw [hi_eq]
        rw [logDist_add_int _ _ (by omega)]
    _ = ∑ q ∈ K ×ˢ B, profile L (q.2 + q.1) * (1 - profile L q.2) *
          Real.log (q.1 : ℝ) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro q hq hqt
      have hqb := mem_product.mp hq
      have hk := mem_Icc.mp hqb.1
      have hj := mem_lawBox.mp hqb.2
      have hnot : q.2 + q.1 ∉ lawBox N := by
        intro hi
        exact hqt (mem_filter.mpr ⟨hq, hi⟩)
      have hi : (N : ℤ) ≤ q.2 + q.1 := by
        rw [mem_lawBox] at hnot
        omega
      have hiL : (L.radius : ℤ) ≤ q.2 + q.1 := by simpa [N] using hi
      simp [profile_eq_zero_of_ge L hiL]
    _ = _ := by
      exact Finset.sum_product _ _ _


theorem two_lowerInteraction_profile (L : BoundedLaw) (hsym : Symmetric L) :
    2 * lowerInteraction (lawBox L.radius)
        (fun i j => profile L i * (1 - profile L j) * logDist i j) =
      ∑ h ∈ Icc (1 : ℤ) (2 * (L.radius : ℤ)),
        Real.log (h : ℝ) * pairExpect L (fun z z' => intPos (|z - z'| - h)) := by
  rw [lowerInteraction_profile_eq_lag, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  have hh0 : 0 ≤ h := by
    have := (mem_Icc.mp hh).1
    omega
  rw [← Finset.sum_mul, sum_profile_lag_int L hsym hh0]
  ring

theorem vacuum_eq_vacuumProfile (i : ℤ) : vacuum i = vacuumProfile i := rfl

/-- Exact reference-energy assembly for the tail profile of a symmetric
bounded integer random variable.  This is the finite identity to which the
Euler--Maclaurin estimate is applied in the paper. -/
theorem profileEnergy_tail (L : BoundedLaw) (hsym : Symmetric L) (t : ℝ) :
    profileEnergy (lawBox L.radius) t (profile L) =
      t ^ 2 - 2 * Real.log t * expect L (fun z => (z : ℝ) ^ 2 / 2) +
        ∑ h ∈ Icc (1 : ℤ) (2 * (L.radius : ℤ)),
          Real.log (h : ℝ) * pairExpect L (fun z z' => intPos (|z - z'| - h)) := by
  rw [profileEnergy_eq_particleHole]
  simp_rw [← vacuum_eq_vacuumProfile]
  rw [sum_profile_area, two_lowerInteraction_profile L hsym]


end RandomizedRounding
end LargestTypicalDegrees
