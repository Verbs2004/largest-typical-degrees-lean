import LargestTypicalDegrees
import Maya

/-!
# Interface between the Maya/hook bijection and the checked energy core
-/

namespace LargestTypicalDegrees

open scoped BigOperators

/-- The finite boxes in `Maya` and in the original energy core coincide. -/
theorem siteBox_eq_supportBox (N : ℕ) : siteBox N = supportBox N := rfl

/-- On the positive-difference branch, the core's symmetric `logPair` is the
ordinary logarithm of `i - j`. -/
theorem logPair_of_lt {i j : ℤ} (hij : j < i) :
    logPair i j = Real.log ((i : ℝ) - (j : ℝ)) := by
  rw [logPair, abs_of_pos]
  have h : (j : ℝ) < (i : ℝ) := by exact_mod_cast hij
  exact sub_pos.mpr h

/-- The interaction part of the paper's `Y(v)`, on a finite site box. -/
noncomputable def mayaLogEnergy (N : ℕ) (v : ℤ → ℝ) : ℝ :=
  2 * ∑ i ∈ supportBox N, ∑ j ∈ supportBox N,
    if j < i then logPair i j * v i * (1 - v j) else 0

/-- At a genuine Maya configuration, `mayaLogEnergy` is exactly twice the
logarithmic hook sum. -/
theorem mayaLogEnergy_eta (μ : YoungDiagram) :
    mayaLogEnergy μ.card (fun i => (eta μ i : ℝ)) =
      2 * ∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2) := by
  unfold mayaLogEnergy
  rw [← siteBox_eq_supportBox, sum_log_hookLength_eq_etaBox]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hij : j < i
  · rw [if_pos hij, if_pos hij, logPair_of_lt hij]
  · rw [if_neg hij, if_neg hij]

end LargestTypicalDegrees
