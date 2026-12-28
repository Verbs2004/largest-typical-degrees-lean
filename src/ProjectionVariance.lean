/-
Exact interval variance/crossing identities for finite real orthogonal
projection kernels.  This is independent of the determinantal law: once its
interval count is represented by independent Bernoulli eigenvalues, the
quantity below is precisely its variance.
-/
import ProjectionStrongRayleigh

open scoped BigOperators Matrix
open Finset

namespace LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagonal-minus-interior second-moment form of projection interval variance. -/
noncomputable def projectionIntervalVariance (K : Matrix ι ι ℝ) (I : Finset ι) : ℝ :=
  (∑ i ∈ I, K i i) - ∑ i ∈ I, ∑ j ∈ I, K i j ^ 2

/-- The kernel mass crossing the boundary of an interval. -/
noncomputable def projectionCrossing (K : Matrix ι ι ℝ) (I : Finset ι) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ Iᶜ, K i j ^ 2

omit [DecidableEq ι] in
/-- Idempotence and symmetry give the row sum of squared kernel entries. -/
theorem sum_sq_row_eq_diag {K : Matrix ι ι ℝ}
    (hKsymm : Kᵀ = K) (hKidem : K * K = K) (i : ι) :
    (∑ j, K i j ^ 2) = K i i := by
  have hpair (a b : ι) : K a b = K b a := by
    have h := congrFun (congrFun hKsymm b) a
    exact h
  calc
    (∑ j, K i j ^ 2) = ∑ j, K i j * K j i := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hpair i j]
      ring
    _ = (K * K) i i := by rw [Matrix.mul_apply]
    _ = K i i := by rw [hKidem]

/-- **Projection interval variance equals the exterior crossing sum.** -/
theorem projectionIntervalVariance_eq_crossing {K : Matrix ι ι ℝ}
    (hKsymm : Kᵀ = K) (hKidem : K * K = K) (I : Finset ι) :
    projectionIntervalVariance K I = projectionCrossing K I := by
  unfold projectionIntervalVariance projectionCrossing
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← sum_sq_row_eq_diag hKsymm hKidem i]
  have hsplit := Finset.sum_add_sum_compl I (fun j => K i j ^ 2)
  linarith

/-- Crossing mass is always nonnegative. -/
theorem projectionCrossing_nonneg (K : Matrix ι ι ℝ) (I : Finset ι) :
    0 ≤ projectionCrossing K I := by
  unfold projectionCrossing
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  positivity

/-- Nonnegativity under the actual projection hypotheses. -/
theorem projectionIntervalVariance_nonneg_of_projection {K : Matrix ι ι ℝ}
    (hKsymm : Kᵀ = K) (hKidem : K * K = K) (I : Finset ι) :
    0 ≤ projectionIntervalVariance K I := by
  rw [projectionIntervalVariance_eq_crossing hKsymm hKidem]
  exact projectionCrossing_nonneg K I

end LargestTypicalDegrees.Concentration
