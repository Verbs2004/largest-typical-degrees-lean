import HookEnergyExpansion
import ArcsineProfileLaw
import ProfileEnergyBox
import CenteredLinearBound

/-!
# Arcsine specialization of the exact hook-energy expansion

Support and zero charge are transferred from the actual randomized-rounding
mixture, whose tail profile is the smoothed arcsine profile.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

open RandomizedRounding

/-- On any box containing the rounded-law support box, the smoothed arcsine
profile agrees with the vacuum outside that box. -/
theorem smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox {t : ℝ} (ht : 0 < t)
    {N : ℕ} (hN : (arcsineRoundedLaw t).radius ≤ N) {i : ℤ} (hi : i ∉ cellBox N) :
    smoothedArcsine t i = vacuumProfile i := by
  by_cases hi0 : i < 0
  · have hir : i < -((arcsineRoundedLaw t).radius : ℤ) := by
      have hiN : i < -(N : ℤ) := by
        by_contra! h
        apply hi
        simp only [cellBox, mem_Icc]
        omega
      omega
    rw [← profile_arcsineRoundedLaw ht, profile_eq_one_of_lt (arcsineRoundedLaw t) hir]
    simp [vacuumProfile, hi0]
  · have hir : ((arcsineRoundedLaw t).radius : ℤ) < i := by
      have hiN : (N : ℤ) < i := by
        by_contra! h
        apply hi
        simp only [cellBox, mem_Icc]
        omega
      omega
    rw [← profile_arcsineRoundedLaw ht, profile_eq_zero_of_ge (arcsineRoundedLaw t) hir.le]
    simp [vacuumProfile, hi0]

/-- The smoothed arcsine profile has zero charge on every box containing the
rounded-law support. -/
theorem sum_smoothedArcsine_sub_vacuumProfile {t : ℝ} (ht : 0 < t)
    {N : ℕ} (hN : (arcsineRoundedLaw t).radius ≤ N) :
    (∑ i ∈ cellBox N, (smoothedArcsine t i - vacuumProfile i)) = 0 := by
  let L := arcsineRoundedLaw t
  have hcharge : (∑ i ∈ lawBox L.radius, (profile L i - RandomizedRounding.vacuum i)) = 0 := by
    rw [sum_profile_charge, expect_id_eq_zero L (symmetric_arcsineRoundedLaw t)]
  have hcharge' : (∑ i ∈ lawBox L.radius,
      (smoothedArcsine t i - vacuumProfile i)) = 0 := by
    simpa only [L, profile_arcsineRoundedLaw ht, RandomizedRounding.vacuum_eq_vacuumProfile] using hcharge
  have hLN : L.radius ≤ N := by simpa only [L] using hN
  have hsub : lawBox L.radius ⊆ cellBox N := by
    intro i hi
    have hi' := mem_lawBox.mp hi
    simp only [cellBox, mem_Icc]
    omega
  calc
    (∑ i ∈ cellBox N, (smoothedArcsine t i - vacuumProfile i)) =
        ∑ i ∈ lawBox L.radius, (smoothedArcsine t i - vacuumProfile i) := by
      symm
      apply Finset.sum_subset hsub
      intro i hiN hir
      have hiR : i ∉ cellBox L.radius := by
        simpa only [cellBox, lawBox] using hir
      rw [smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox ht (N := L.radius) le_rfl hiR]
      ring
    _ = 0 := hcharge'

/-- The actual Maya configuration has zero charge in the profile API. -/
theorem sum_eta_sub_vacuumProfile (μ : YoungDiagram) :
    (∑ i ∈ cellBox μ.card, ((eta μ i : ℝ) - vacuumProfile i)) = 0 := by
  simpa only [← vacuum_cast_eq_vacuumProfile, cellBox_eq_supportBox,
    siteBox_eq_supportBox] using maya_netCharge_etaBox μ

/-- A bounded-law tail profile is nonincreasing. -/
theorem antitone_profile (L : BoundedLaw) : Antitone (profile L) := by
  intro i j hij
  unfold profile RandomizedRounding.expect
  apply Finset.sum_le_sum
  intro z hz
  apply mul_le_mul_of_nonneg_left _ (L.mass_nonneg z)
  simp only [tail]
  split_ifs <;> norm_num at *
  all_goals omega

/-- The smoothed arcsine profile is nonincreasing on integer sites. -/
theorem antitone_smoothedArcsine {t : ℝ} (ht : 0 < t) :
    Antitone (smoothedArcsine t) := by
  intro i j hij
  rw [← profile_arcsineRoundedLaw ht, ← profile_arcsineRoundedLaw ht]
  exact antitone_profile (arcsineRoundedLaw t) hij

/-- On any larger energy box, the arcsine reference energy is exactly the
accepted moment expansion on the rounded-law support box. -/
theorem profileEnergy_arcsine_eq_tail {t : ℝ} (ht : 0 < t)
    {N : ℕ} (hN : (arcsineRoundedLaw t).radius ≤ N) (s : ℝ) :
    profileEnergy (cellBox N) s (smoothedArcsine t) =
      s ^ 2 - 2 * Real.log s * RandomizedRounding.expect (arcsineRoundedLaw t) (fun z => (z : ℝ) ^ 2 / 2) +
        ∑ h ∈ Icc (1 : ℤ) (2 * ((arcsineRoundedLaw t).radius : ℤ)),
          Real.log (h : ℝ) * pairExpect (arcsineRoundedLaw t)
            (fun z z' => intPos (|z - z'| - h)) := by
  calc
    profileEnergy (cellBox N) s (smoothedArcsine t) =
        profileEnergy (cellBox (arcsineRoundedLaw t).radius) s (smoothedArcsine t) := by
      apply profileEnergy_cellBox_eq_of_le hN
      intro i hi
      exact smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox ht (N := (arcsineRoundedLaw t).radius)
        le_rfl hi
    _ = profileEnergy (lawBox (arcsineRoundedLaw t).radius) s
          (profile (arcsineRoundedLaw t)) := by
      have hfun : smoothedArcsine t = profile (arcsineRoundedLaw t) := by
        funext i
        exact (profile_arcsineRoundedLaw ht i).symm
      simp only [cellBox, lawBox]
      rw [hfun]
    _ = _ := profileEnergy_tail (arcsineRoundedLaw t) (symmetric_arcsineRoundedLaw t) s

/-- Zero charge of an actual Maya perturbation from the smoothed arcsine
reference profile. -/
theorem sum_mayaPerturbation_arcsine {t : ℝ} (ht : 0 < t) (μ : YoungDiagram)
    (hbox : (arcsineRoundedLaw t).radius ≤ μ.card) :
    (∑ i ∈ cellBox μ.card, mayaPerturbation μ (smoothedArcsine t) i) = 0 := by
  have heta := sum_eta_sub_vacuumProfile μ
  have href := sum_smoothedArcsine_sub_vacuumProfile ht hbox
  change (∑ i ∈ cellBox μ.card, ((eta μ i : ℝ) - smoothedArcsine t i)) = 0
  calc
    _ = (∑ i ∈ cellBox μ.card, ((eta μ i : ℝ) - vacuumProfile i)) -
        ∑ i ∈ cellBox μ.card, (smoothedArcsine t i - vacuumProfile i) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      ring
    _ = 0 := by rw [heta, href]; ring

/-- The actual arcsine reference profile satisfies both hypotheses of the exact
hook-energy expansion whenever its rounded-law support lies in the cardinality
box. -/
theorem tableauInformation_eq_arcsineReference_add_intervalEnergy {t : ℝ}
    (ht : 0 < t) (μ : YoungDiagram) (hbox : (arcsineRoundedLaw t).radius ≤ μ.card) :
    tableauInformation μ =
      profileEnergy (cellBox μ.card) (Real.sqrt (μ.card : ℝ)) (smoothedArcsine t) +
      factorialLinearDefect μ.card -
      2 * (∑ i ∈ cellBox μ.card,
        truncPotential (Real.sqrt (μ.card : ℝ)) (2 * μ.card) (smoothedArcsine t) i *
          mayaPerturbation μ (smoothedArcsine t) i) +
      totalIntervalEnergy μ.card (mayaPerturbation μ (smoothedArcsine t)) -
      Real.log 2 * binaryReferenceDiagonal μ.card (smoothedArcsine t) -
      Real.log 2 * binaryReferenceLinear μ.card (smoothedArcsine t)
        (mayaPerturbation μ (smoothedArcsine t)) := by
  apply tableauInformation_eq_reference_add_intervalEnergy
  · intro i hi
    exact smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox ht hbox hi
  · exact sum_mayaPerturbation_arcsine ht μ hbox

/-- The centered diagonal of the arcsine reference is exactly half the
absolute-difference moment of the rounded law. -/
theorem binaryReferenceDiagonal_arcsine {t : ℝ} (ht : 0 < t)
    {N : ℕ} (hN : (arcsineRoundedLaw t).radius ≤ N) :
    binaryReferenceDiagonal N (smoothedArcsine t) =
      (1 / 2 : ℝ) * pairExpect (arcsineRoundedLaw t) (fun z z' => |(z - z' : ℤ)|) := by
  have hsub : lawBox (arcsineRoundedLaw t).radius ⊆ cellBox N := by
    intro i hi
    have hi' := mem_lawBox.mp hi
    simp only [cellBox, mem_Icc]
    omega
  unfold binaryReferenceDiagonal
  calc
    _ = ∑ i ∈ lawBox (arcsineRoundedLaw t).radius,
        smoothedArcsine t i * (1 - smoothedArcsine t i) := by
      symm
      apply Finset.sum_subset hsub
      intro i hiN hiR
      have hiR' : i ∉ cellBox (arcsineRoundedLaw t).radius := by
        simpa only [cellBox, lawBox] using hiR
      rw [smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox ht
        (N := (arcsineRoundedLaw t).radius) le_rfl hiR']
      by_cases hi0 : i < 0 <;> simp [vacuumProfile, hi0]
    _ = ∑ i ∈ lawBox (arcsineRoundedLaw t).radius,
        profile (arcsineRoundedLaw t) i * (1 - profile (arcsineRoundedLaw t) i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [profile_arcsineRoundedLaw ht]
    _ = _ := sum_profile_variance (arcsineRoundedLaw t) (symmetric_arcsineRoundedLaw t)

/-- Abel's bound for the centered linear term of an actual arcsine/Maya
perturbation. -/
theorem abs_binaryReferenceLinear_arcsine_le_two {t : ℝ} (ht : 0 < t)
    (μ : YoungDiagram) (hbox : (arcsineRoundedLaw t).radius ≤ μ.card)
    (B : ℝ) (hB : 0 ≤ B)
    (hcum : ∀ r ≤ 2 * μ.card + 1, |∑ k ∈ Finset.range r,
      mayaPerturbation μ (smoothedArcsine t) (-(μ.card : ℤ) + (k : ℤ))| ≤ B) :
    |binaryReferenceLinear μ.card (smoothedArcsine t)
      (mayaPerturbation μ (smoothedArcsine t))| ≤ 2 * B := by
  apply abs_binaryReferenceLinear_le_two μ.card (smoothedArcsine t)
    (mayaPerturbation μ (smoothedArcsine t)) (antitone_smoothedArcsine ht)
    (smoothedArcsine_nonneg t) (smoothedArcsine_le_one t)
  · intro i hi
    simp only [mayaPerturbation]
    rw [eta_cast_eq_vacuumProfile_of_notMem_cellBox hi,
      smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox ht hbox hi]
    ring
  · exact sum_mayaPerturbation_arcsine ht μ hbox
  · exact hB
  · exact hcum

end LargestTypicalDegrees
