/-
Normalization of the BOO `L`-ensemble atom series.
-/
import PlancherelLAtom

namespace LargestTypicalDegrees

open scoped BigOperators Matrix ENNReal Nat NNReal
open Finset
open Concentration
open PlancherelMaya Poissonized

/-- Unnormalized BOO atom attached to a ranked Young diagram. -/
noncomputable def booLAtom (t : ℝ≥0) (Λ : AllYoungDiagrams) : ℝ :=
  principalMinor (booLSiteMatrix (t : ℝ)) (mayaDefectSites Λ.2.1)

lemma booLAtom_nonneg (t : ℝ≥0) (Λ : AllYoungDiagrams) : 0 ≤ booLAtom t Λ := by
  obtain ⟨n, μ⟩ := Λ
  rw [booLAtom, principalMinor_booLSite]
  positivity

/-- **BOO partition function.**  The unnormalized atom series sums to `exp (t²)`. -/
theorem hasSum_booLAtom (t : ℝ≥0) :
    HasSum (booLAtom t) (Real.exp ((t : ℝ) ^ 2)) := by
  let p := poissonizedPlancherelPMF (t ^ 2)
  have hmass (Λ : AllYoungDiagrams) :
      (p Λ).toReal = Real.exp (-(t : ℝ) ^ 2) * booLAtom t Λ := by
    obtain ⟨n, μ⟩ := Λ
    rw [← poissonizedPlancherelMayaPMF_apply_image, poissonizedPlancherelMayaPMF_apply_image_eq_booL]
    exact ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) (booLAtom_nonneg t ⟨n, μ⟩))
  have hreal : HasSum (fun Λ => (p Λ).toReal) 1 := by
    have hreal0 := ENNReal.hasSum_toReal (PMF.tsum_coe_ne_top p)
    have hsum : (∑' x, p x) = 1 := PMF.tsum_coe p
    rw [← ENNReal.tsum_toReal_eq (fun a => p.apply_ne_top a), hsum] at hreal0
    simpa using hreal0
  have hreal' : HasSum (fun Λ => Real.exp (-(t : ℝ) ^ 2) * booLAtom t Λ) 1 := by
    exact hreal.congr_fun (fun Λ => (hmass Λ).symm)
  have hmul := hreal'.mul_left (Real.exp ((t : ℝ) ^ 2))
  simp only [mul_one] at hmul
  have hterm : (fun Λ => Real.exp ((t : ℝ) ^ 2) *
      (Real.exp (-(t : ℝ) ^ 2) * booLAtom t Λ)) = booLAtom t := by
    funext Λ
    rw [← mul_assoc, ← Real.exp_add]
    simp
  rw [hterm] at hmul
  exact hmul


/-- The infinite BOO normalization in `tsum` form. -/
theorem tsum_booLAtom (t : ℝ≥0) :
    (∑' Λ : AllYoungDiagrams, booLAtom t Λ) = Real.exp ((t : ℝ) ^ 2) :=
  (hasSum_booLAtom t).tsum_eq

end LargestTypicalDegrees
