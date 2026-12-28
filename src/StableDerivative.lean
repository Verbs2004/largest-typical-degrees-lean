/-
One-variable Gauss--Lucas slices for the strict strong-Rayleigh predicate.
-/
import StableBasic
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Analysis.Complex.Convex

open scoped BigOperators Polynomial
open Finset

namespace LargestTypicalDegrees.Concentration.Phase6

/-- If all roots of a complex polynomial lie in the closed lower half-plane,
then every derivative root does too, provided the polynomial is nonconstant. -/
theorem im_le_zero_of_derivative_root {q : ℂ[X]} {z : ℂ}
    (hq : 0 < q.degree) (hroots : ∀ w ∈ q.roots.toFinset, w.im ≤ 0)
    (hz : z ∈ q.derivative.rootSet ℂ) : z.im ≤ 0 := by
  have hsub := q.rootSet_derivative_subset_convexHull_rootSet hq hz
  have hset : q.rootSet ℂ ⊆ {w : ℂ | w.im ≤ 0} := by
    intro w hw
    rw [Polynomial.mem_rootSet] at hw
    by_cases hq0 : q = 0
    · simp [hq0] at hw
    have hwroot : w ∈ q.roots := (Polynomial.mem_roots hq0).mpr hw.2
    exact hroots w (Multiset.mem_toFinset.mpr hwroot)
  exact (convexHull_min hset (convex_halfSpace_im_le 0)) hsub

/-- A slice-stable polynomial has no derivative zero on upper-half-plane slices
at which that slice is nonconstant. -/
theorem eval_derivative_ne_zero_of_slice {q : ℂ[X]} {z : ℂ}
    (hz : 0 < z.im) (hupper : ∀ w : ℂ, 0 < w.im → q.eval w ≠ 0)
    (hq : 0 < q.degree) : q.derivative.eval z ≠ 0 := by
  intro hzero
  have hroot : z ∈ q.derivative.rootSet ℂ := by
    rw [Polynomial.mem_rootSet]
    constructor
    · exact Polynomial.derivative_ne_zero.mpr
        (pos_iff_ne_zero.mp (Polynomial.natDegree_pos_iff_degree_pos.mpr hq))
    · simpa using hzero
  have him := im_le_zero_of_derivative_root hq (fun w hw => by
    by_contra hneg
    have hpos : 0 < w.im := lt_of_not_ge hneg
    have hw' : w ∈ q.roots := Multiset.mem_toFinset.mp hw
    have hq0 : q ≠ 0 := by
      intro h
      rw [h] at hq
      simp at hq
    exact hupper w hpos ((Polynomial.mem_roots hq0).mp hw')) hroot
  exact (not_le_of_gt hz) him

end LargestTypicalDegrees.Concentration.Phase6
