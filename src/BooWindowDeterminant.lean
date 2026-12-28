import BooResolventApproximation
import LEnsemble
import Mathlib.Topology.Instances.Matrix

/-!
# Determinant limits on fixed BOO windows

The entrywise finite-resolvent approximation is lifted to compressed matrices
and to every real generating-variable tilt on a fixed finite window.
-/

noncomputable section

open scoped BigOperators Matrix Topology
open Finset Filter

namespace LargestTypicalDegrees

open Concentration

/-- Canonical embedding of a smaller finite site window into a larger one. -/
def booWindowEmbedding {I F : Finset ℤ} (h : I ⊆ F) : I ↪ F where
  toFun i := ⟨i.1, h i.2⟩
  inj' a b hab := by
    apply Subtype.ext
    exact congrArg (fun x : F => x.1) hab

/-- The finite resolvent on `F ∪ I`, compressed to the fixed window `I`. -/
noncomputable def booFiniteWindowKernel (t : ℝ) (I F : Finset ℤ) : Matrix I I ℝ :=
  (booFiniteResolvent t (F ∪ I)).submatrix
    (booWindowEmbedding (Finset.subset_union_right : I ⊆ F ∪ I))
    (booWindowEmbedding (Finset.subset_union_right : I ⊆ F ∪ I))

/-- The bilateral BOO correlation kernel compressed to a fixed window. -/
noncomputable def booCorrelationWindowKernelApprox (t : ℝ) (I : Finset ℤ) : Matrix I I ℝ :=
  (booCorrelationMatrix t).submatrix Subtype.val Subtype.val

/-- Adding a fixed finite window preserves cofinal convergence. -/
lemma tendsto_union_window_atTop (I : Finset ℤ) :
    Tendsto (fun F : Finset ℤ => F ∪ I) atTop atTop := by
  exact tendsto_atTop_mono (fun F => (Finset.subset_union_left : F ⊆ F ∪ I)) tendsto_id

/-- Matrix convergence of finite BOO resolvents on every fixed window. -/
theorem tendsto_booFiniteWindowKernel (t : ℝ) (I : Finset ℤ) :
    Tendsto (booFiniteWindowKernel t I) atTop (𝓝 (booCorrelationWindowKernelApprox t I)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  let D : Finset ℤ → ℝ := fun F =>
    booFiniteWindowKernel t I F i j - booCorrelationWindowKernelApprox t I i j
  have hbound (F : Finset ℤ) :
      (D F) ^ 2 ≤ booCorrelationRowTail t i.1 (F ∪ I) * booLArrayTail t (F ∪ I) := by
    exact booFiniteResolvent_error_sq_le t (F ∪ I)
      (booWindowEmbedding (Finset.subset_union_right : I ⊆ F ∪ I) i)
      (booWindowEmbedding (Finset.subset_union_right : I ⊆ F ∪ I) j)
  have hprod : Tendsto (fun F : Finset ℤ =>
      booCorrelationRowTail t i.1 (F ∪ I) * booLArrayTail t (F ∪ I)) atTop (𝓝 0) := by
    have hK := (tendsto_booCorrelationRowTail t i.1).comp (tendsto_union_window_atTop I)
    have hL := (tendsto_booLArrayTail t).comp (tendsto_union_window_atTop I)
    simpa using hK.mul hL
  have hsq : Tendsto (fun F => (D F) ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun F => sq_nonneg (D F)) hbound
    exact hprod
  have habs : Tendsto (fun F => |D F|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq.sqrt
  have hzero : Tendsto D atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero D).2
    simpa only [Function.comp_def] using habs
  have hconst : Tendsto (fun _ : Finset ℤ => booCorrelationWindowKernelApprox t I i j)
      atTop (𝓝 (booCorrelationWindowKernelApprox t I i j)) := tendsto_const_nhds
  simpa only [D, sub_add_cancel, zero_add] using hzero.add hconst

/-- Continuity of a real projection tilt in its kernel. -/
lemma continuous_realProjectionTilt_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℝ) : Continuous (fun K : Matrix ι ι ℝ => realProjectionTilt K z) := by
  apply continuous_matrix
  intro i j
  have he : (fun K : Matrix ι ι ℝ => realProjectionTilt K z i j) =
      (fun K => (if i = j then (1 : ℝ) else 0) + (z i - 1) * K i j) := by
    funext K
    simp [realProjectionTilt, Matrix.mul_apply, Matrix.diagonal, Matrix.one_apply]
  rw [he]
  exact continuous_const.add (continuous_const.mul (continuous_apply_apply i j))

/-- Convergence of every real generating tilt on a fixed BOO window. -/
theorem tendsto_realProjectionTilt_booFiniteWindowKernel (t : ℝ) (I : Finset ℤ)
    (z : I → ℝ) :
    Tendsto (fun F => realProjectionTilt (booFiniteWindowKernel t I F) z) atTop
      (𝓝 (realProjectionTilt (booCorrelationWindowKernelApprox t I) z)) := by
  exact ((continuous_realProjectionTilt_kernel z).tendsto _).comp
    (tendsto_booFiniteWindowKernel t I)

/-- **Determinant convergence for every finite-window generating function.** -/
theorem tendsto_det_realProjectionTilt_booFiniteWindowKernel (t : ℝ) (I : Finset ℤ)
    (z : I → ℝ) :
    Tendsto (fun F => (realProjectionTilt (booFiniteWindowKernel t I F) z).det) atTop
      (𝓝 ((realProjectionTilt (booCorrelationWindowKernelApprox t I) z).det)) := by
  exact (continuous_id.matrix_det.tendsto _).comp
    (tendsto_realProjectionTilt_booFiniteWindowKernel t I z)

/-- Principal-minor convergence is the special case of determinant convergence
with zero variables at required sites and one elsewhere. -/
theorem tendsto_principalMinor_booFiniteWindowKernel (t : ℝ) (I : Finset ℤ)
    (A : Finset I) :
    Tendsto (fun F => principalMinor (booFiniteWindowKernel t I F) A) atTop
      (𝓝 (principalMinor (booCorrelationWindowKernelApprox t I) A)) := by
  have hmat := tendsto_booFiniteWindowKernel t I
  have hsub : Tendsto (fun F => (booFiniteWindowKernel t I F).submatrix
      ((↑) : A → I) ((↑) : A → I)) atTop
      (𝓝 ((booCorrelationWindowKernelApprox t I).submatrix Subtype.val Subtype.val)) := by
    apply tendsto_pi_nhds.mpr
    intro a
    apply tendsto_pi_nhds.mpr
    intro b
    exact (continuous_apply_apply a.1 b.1).tendsto _ |>.comp hmat
  exact (continuous_id.matrix_det.tendsto _).comp hsub

end LargestTypicalDegrees
