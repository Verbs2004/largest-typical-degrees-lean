import GlobalLowInformation
import CanonicalDimensionAdapter

/-!
# Unconditional global maximal-degree upper bound

A degree maximizer either has large information, in which case the desired
bound is immediate, or it satisfies the RSK side-length bound and the uniform
low-information estimate.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- **Eventual upper bound for the actual maximal standard-tableau degree.** -/
theorem eventual_log_maxStandardTableauDegree_upper :
    ∀ᶠ n : ℕ in atTop,
      Real.log (maxStandardTableauDegree n : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
          maximalDegreeConstant * Real.sqrt (n : ℝ) ≤
        (actualGlobalErrorConstant (2 * |maximalDegreeConstant| + 1) / 2) *
          paperMaxDegreeError n := by
  let Cinfo := 2 * |maximalDegreeConstant| + 1
  have hCinfo : 0 < Cinfo := by dsimp [Cinfo]; positivity
  obtain ⟨C0, hC0, hside⟩ := SideLength.sideLength_unconditional hCinfo
  filter_upwards [eventual_lowInformation_global_bound C0 Cinfo hCinfo,
    eventually_paperMaxDegreeError_nonneg, eventually_ge_atTop 1] with n hlow hP hn
  obtain ⟨P, hPmax⟩ := exists_standardTableauDegree_eq_max n
  let μ : YoungDiagramOf n := partitionYoungDiagramEquiv n P
  have hn0 : 0 < n := by omega
  have hInfo : tableauInformation μ.1 = Real.log (n.factorial : ℝ) -
      2 * Real.log (maxStandardTableauDegree n : ℝ) := by
    change Real.log (μ.1.card.factorial : ℝ) -
      2 * Real.log (StandardYoungTableau.count μ.1 : ℝ) = _
    rw [μ.2]
    change Real.log (n.factorial : ℝ) - 2 * Real.log (standardTableauDegree P : ℝ) = _
    rw [hPmax]
  have hexpr : Real.log (maxStandardTableauDegree n : ℝ) -
      (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        maximalDegreeConstant * Real.sqrt (n : ℝ) =
      maximalDegreeConstant * arcsineScale n - tableauInformation μ.1 / 2 := by
    rw [hInfo]
    unfold arcsineScale
    ring
  have hCe : 0 ≤ actualGlobalErrorConstant Cinfo := actualGlobalErrorConstant_nonneg _
  by_cases hlowInfo : tableauInformation μ.1 ≤ Cinfo * arcsineScale n
  · have hsides := hside n hn0 μ (by simpa only [arcsineScale] using hlowInfo)
    have hrow : (μ.1.rowLen 0 : ℝ) < C0 * arcsineScale n := by
      simpa only [arcsineScale] using hsides.1
    have hcol : (μ.1.colLen 0 : ℝ) < C0 * arcsineScale n := by
      simpa only [arcsineScale] using hsides.2
    have H := hlow μ hlowInfo hrow hcol
    rw [hexpr]
    dsimp only [Cinfo] at H ⊢
    nlinarith
  · have hhi : Cinfo * arcsineScale n < tableauInformation μ.1 := lt_of_not_ge hlowInfo
    have ht0 : 0 < arcsineScale n := Real.sqrt_pos.2 (by exact_mod_cast hn0)
    have hd : maximalDegreeConstant ≤ |maximalDegreeConstant| := le_abs_self _
    have hexpr0 : Real.log (maxStandardTableauDegree n : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
          maximalDegreeConstant * Real.sqrt (n : ℝ) ≤ 0 := by
      rw [hexpr]
      dsimp [Cinfo] at hhi
      nlinarith
    exact hexpr0.trans (mul_nonneg (by positivity) hP)

end LargestTypicalDegrees
