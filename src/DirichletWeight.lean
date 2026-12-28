/-
Finite Dirichlet-kernel bounds and the logarithmic Abel transform used in
Step 2 of the Poissonized mean estimate.
-/
import Mathlib

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees.PoissonMean

open Real intervalIntegral

/-- `D_h(u) = ∑_{j=1}^h cos (j*u)`, with indices shifted to start at zero. -/
noncomputable def cosinePartialSum (h : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range h, Real.cos (((i + 1 : ℕ) : ℝ) * u)

/-- The trivial bound, valid at every point including `u = 0`. -/
lemma abs_cosinePartialSum_le_card (h : ℕ) (u : ℝ) :
    |cosinePartialSum h u| ≤ (h : ℝ) := by
  calc
    |cosinePartialSum h u| ≤
        ∑ i ∈ Finset.range h, |Real.cos (((i + 1 : ℕ) : ℝ) * u)| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range h, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact Real.abs_cos_le_one _
    _ = (h : ℝ) := by simp

/-- The oscillatory Dirichlet-kernel bound away from `2πℤ`. -/
lemma abs_cosinePartialSum_le_inv_abs_sin (h : ℕ) (u : ℝ)
    (hs : Real.sin (u / 2) ≠ 0) :
    |cosinePartialSum h u| ≤ 1 / |Real.sin (u / 2)| := by
  have hsum : (∑ i ∈ Finset.range h, Real.cos (u * (i : ℝ) + u)) =
      cosinePartialSum h u := by
    unfold cosinePartialSum
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    push_cast
    ring
  have hD : Real.sin (u / 2) * cosinePartialSum h u =
      Real.sin ((h : ℝ) * u / 2) *
        Real.cos (((h : ℝ) - 1) * u / 2 + u) := by
    rw [← hsum]
    exact Real.sin_mul_sum_cos h u u
  have habs : |Real.sin (u / 2) * cosinePartialSum h u| ≤ 1 := by
    rw [hD, abs_mul]
    calc
      |Real.sin ((h : ℝ) * u / 2)| *
          |Real.cos (((h : ℝ) - 1) * u / 2 + u)| ≤ 1 * 1 :=
        mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  apply (le_div_iff₀ (abs_pos.mpr hs)).2
  rw [mul_comm, ← abs_mul]
  exact habs

/-- The combined bound used for dyadic/near-origin splitting of the Dirichlet
kernel's `L¹` norm. -/
lemma abs_cosinePartialSum_le_min (h : ℕ) (u : ℝ)
    (hs : Real.sin (u / 2) ≠ 0) :
    |cosinePartialSum h u| ≤ min (h : ℝ) (1 / |Real.sin (u / 2)|) := by
  exact le_min (abs_cosinePartialSum_le_card h u)
    (abs_cosinePartialSum_le_inv_abs_sin h u hs)

/-- `w_K(u) = ∑_{h=1}^K log h * cos (h*u)`. -/
noncomputable def logCosineWeight (K : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range K,
    Real.log ((i + 1 : ℕ) : ℝ) * Real.cos (((i + 1 : ℕ) : ℝ) * u)

/-- Exact Abel summation for the logarithmic cosine weight. -/
theorem logCosineWeight_eq_abel (K : ℕ) (u : ℝ) :
    logCosineWeight K u =
      Real.log (((K - 1 + 1 : ℕ) : ℝ)) * cosinePartialSum K u -
        ∑ i ∈ Finset.range (K - 1),
          (Real.log (((i + 2 : ℕ) : ℝ)) - Real.log (((i + 1 : ℕ) : ℝ))) *
            cosinePartialSum (i + 1) u := by
  simpa only [logCosineWeight, cosinePartialSum, smul_eq_mul] using
    (Finset.sum_range_by_parts
      (fun i : ℕ => Real.log (((i + 1 : ℕ) : ℝ)))
      (fun i : ℕ => Real.cos (((i + 1 : ℕ) : ℝ) * u)) K)

/-- The boundary coefficient is `log K`, including the degenerate case `K=0`
because `log 0 = log 1 = 0` in Lean and the empty partial sum vanishes. -/
theorem logCosineWeight_eq_abel_log (K : ℕ) (u : ℝ) :
    logCosineWeight K u =
      Real.log (K : ℝ) * cosinePartialSum K u -
        ∑ i ∈ Finset.range (K - 1),
          (Real.log (((i + 2 : ℕ) : ℝ)) - Real.log (((i + 1 : ℕ) : ℝ))) *
            cosinePartialSum (i + 1) u := by
  rw [logCosineWeight_eq_abel]
  cases K with
  | zero => simp [cosinePartialSum]
  | succ K => simp

/-- The differences in the Abel formula are `log (1 + 1/(i+1))`. -/
lemma log_succ_sub_log_eq_log_one_add_inv (i : ℕ) :
    Real.log (((i + 2 : ℕ) : ℝ)) - Real.log (((i + 1 : ℕ) : ℝ)) =
      Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) := by
  have hi : (0 : ℝ) < (((i + 1 : ℕ) : ℝ)) := by positivity
  rw [← Real.log_div (by positivity) hi.ne']
  congr 1
  field_simp
  norm_cast

/-- The exact form used in the paper:
`w_K = log K * D_K - ∑_{h<K} log(1+1/h) * D_h`. -/
theorem logCosineWeight_eq_logRatio_abel (K : ℕ) (u : ℝ) :
    logCosineWeight K u =
      Real.log (K : ℝ) * cosinePartialSum K u -
        ∑ i ∈ Finset.range (K - 1),
          Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) *
            cosinePartialSum (i + 1) u := by
  rw [logCosineWeight_eq_abel_log]
  have hsum : (∑ i ∈ Finset.range (K - 1),
      (Real.log (((i + 2 : ℕ) : ℝ)) - Real.log (((i + 1 : ℕ) : ℝ))) *
        cosinePartialSum (i + 1) u) =
      ∑ i ∈ Finset.range (K - 1),
        Real.log (1 + 1 / (((i + 1 : ℕ) : ℝ))) *
          cosinePartialSum (i + 1) u := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [log_succ_sub_log_eq_log_one_add_inv]
  rw [hsum]

end LargestTypicalDegrees.PoissonMean
