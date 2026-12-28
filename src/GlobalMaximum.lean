import GlobalMaximumUpper

/-!
# Global maximal-degree asymptotic and canonical consequences

The proved upper bound is combined with the accepted actual rounded-partition
lower bound.  The resulting estimate uses exactly `paperMaxDegreeError` and is
immediately usable by the canonical Specht-labelled character table.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter Asymptotics

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The nested square root is the fourth-root power. -/
theorem sqrt_arcsineScale_eq_quarter (n : ℕ) :
    √(arcsineScale n) = (n : ℝ) ^ ((1 : ℝ) / 4) := by
  unfold arcsineScale
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

/-- **Unconditional global maximal-degree asymptotic with the paper's error.** -/
theorem maximal_degree_asymptotic_global :
    (fun n : ℕ => Real.log (maxStandardTableauDegree n : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        maximalDegreeConstant * Real.sqrt (n : ℝ)) =O[atTop]
      paperMaxDegreeError := by
  let Cupper := actualGlobalErrorConstant (2 * |maximalDegreeConstant| + 1) / 2
  let Clower := (293 + 2 * uniformFirstVariationBound) / 2
  have hCupper : 0 ≤ Cupper := by
    dsimp [Cupper]
    have := actualGlobalErrorConstant_nonneg (2 * |maximalDegreeConstant| + 1)
    positivity
  have hClower : 0 ≤ Clower := by
    dsimp [Clower]
    have := uniformFirstVariationBound_nonneg
    positivity
  have hLower : ∀ᶠ n : ℕ in atTop,
      -Clower * paperMaxDegreeError n ≤
        Real.log (maxStandardTableauDegree n : ℝ) -
          (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
            maximalDegreeConstant * Real.sqrt (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 16, eventually_paperMaxDegreeError_nonneg] with n hn hP
    have hn1 : 1 ≤ n := by omega
    have H := half_log_factorial_sub_maximalDegreeConstant_mul_scale_sub_quarter_le_log_max hn1 hn
    have hlog : 1 ≤ Real.log (n : ℝ) := one_le_log_nat_of_four_le (by omega)
    have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hroot : √(arcsineScale n) ≤ paperMaxDegreeError n := by
      rw [sqrt_arcsineScale_eq_quarter]
      unfold paperMaxDegreeError
      have hpow : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le hn1R (by norm_num)
      exact hpow.trans (by
        have hmul := mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg (show 0 ≤ (n : ℝ) by positivity) ((1 : ℝ) / 3))
        simpa using hmul)
    have hmul := mul_le_mul_of_nonneg_left hroot hClower
    change -Clower * paperMaxDegreeError n ≤ Real.log (maxStandardTableauDegree n : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) + maximalDegreeConstant * arcsineScale n
    dsimp [Clower] at hmul ⊢
    nlinarith [H]
  apply IsBigO.of_bound (max Cupper Clower)
  filter_upwards [eventual_log_maxStandardTableauDegree_upper, hLower,
    eventually_paperMaxDegreeError_nonneg] with n hu hl hP
  have hCu : Cupper ≤ max Cupper Clower := le_max_left _ _
  have hCl : Clower ≤ max Cupper Clower := le_max_right _ _
  have hu' : Real.log (maxStandardTableauDegree n : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        maximalDegreeConstant * Real.sqrt (n : ℝ) ≤
      max Cupper Clower * paperMaxDegreeError n := by
    have hmul := mul_le_mul_of_nonneg_right hCu hP
    exact hu.trans hmul
  have hl' : -(max Cupper Clower * paperMaxDegreeError n) ≤
      Real.log (maxStandardTableauDegree n : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
          maximalDegreeConstant * Real.sqrt (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hCl hP
    nlinarith [hl]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hP]
  exact abs_le.mpr ⟨hl', hu'⟩

/-- The canonical Specht-labelled table inherits the proved maximal-degree
asymptotic, with no entropy or coupling input. -/
theorem canonical_maximal_degree_asymptotic_global :
    (fun n : ℕ => Real.log ((canonicalSymmetricSaxlPartitionTable n).table.maxDegree : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        maximalDegreeConstant * Real.sqrt (n : ℝ)) =O[atTop]
      paperMaxDegreeError := by
  exact maximal_degree_asymptotic_of_standardTableau
    canonicalSymmetricSaxlPartitionTable
    (fun _ P => canonicalSymmetricSaxlPartitionTable_degree_eq_standardTableau P)
    maximal_degree_asymptotic_global

/-- The maximal-Kronecker upper and lower bounds are now unconditional for the
actual canonical Specht labels. -/
theorem canonical_maximal_kronecker_asymptotic_global :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log ((canonicalSymmetricSaxlPartitionTable n).table.maxCoeff : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) -
          maximalDegreeConstant * Real.sqrt (n : ℝ) + C * paperMaxDegreeError n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) -
          (2 * maximalDegreeConstant + Real.pi / Real.sqrt 6) * Real.sqrt (n : ℝ) -
            ε * Real.sqrt (n : ℝ) ≤
        Real.log ((canonicalSymmetricSaxlPartitionTable n).table.maxCoeff : ℝ)) := by
  exact PartitionRealCharacterTable.maximal_kronecker_asymptotic_of_maxDegree
    canonicalSymmetricSaxlPartitionTable canonical_maximal_degree_asymptotic_global

/-- Integration adapter: only the entropy-tail input remains when constructing
`CanonicalMainInputs`. -/
theorem canonicalMainInputs_of_entropy_global {H : ℝ}
    (entropy : StandardTableauEntropyTail canonicalSymmetricSaxlPartitionTable H) :
    CanonicalMainInputs maximalDegreeConstant H :=
  ⟨maximal_degree_asymptotic_global, entropy⟩

end LargestTypicalDegrees
