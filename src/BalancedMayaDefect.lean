/-
Sign-balanced finite vacuum-defect sets are Maya defect sets of diagrams.

This is the combinatorial converse to vanishing of BOO minors on unbalanced
sets.  The construction uses the accepted finite inverse Maya theorem.
-/
import PlancherelDefectGeneratingBase
import BooUnbalancedMinor
import FiniteMayaInverse

noncomputable section

open scoped BigOperators Matrix ENNReal Nat NNReal Classical
open Finset MeasureTheory

namespace LargestTypicalDegrees

open Concentration PlancherelMaya

/-- Cardinality of a sign subtype as the corresponding filtered finite set. -/
lemma fintypeCard_signSubtype (S : Finset ℤ) (p : ℤ → Prop) [DecidablePred p] :
    Fintype.card {i : S // p (i : ℤ)} = (S.filter p).card := by
  let f : {i : S // p (i : ℤ)} → (S.filter p) :=
    fun i => ⟨(i : ℤ), Finset.mem_filter.mpr ⟨i.1.2, i.2⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun x : S.filter p => (x : ℤ)) hab
    · intro j
      have hj := Finset.mem_filter.mp j.2
      refine ⟨⟨⟨j.1, hj.1⟩, hj.2⟩, ?_⟩
      rfl
  simpa using Fintype.card_of_bijective hf

/-- Equal numbers of nonnegative and negative defect sites. -/
def MayaSignBalanced (S : Finset ℤ) : Prop :=
  (S.filter fun i => 0 ≤ i).card = (S.filter fun i => i < 0).card

/-- Every nonzero BOO atom is sign-balanced. -/
theorem mayaSignBalanced_of_principalMinor_booLSite_ne_zero
    {t : ℝ} {S : Finset ℤ} (h : principalMinor (booLSiteMatrix t) S ≠ 0) :
    MayaSignBalanced S := by
  have hc := signCard_eq_of_principalMinor_booLSite_ne_zero h
  unfold MayaSignBalanced
  rw [← fintypeCard_signSubtype S (fun i => 0 ≤ i),
    ← fintypeCard_signSubtype S (fun i => i < 0)]
  exact hc

/-- Charge of a vacuum flip on any finite set containing the flipped sites. -/
theorem sum_flipVacuum_sub_vacuum (S B : Finset ℤ) (hSB : S ⊆ B) :
    (∑ i ∈ B, ((((flipVacuum S i).toNat : ℤ) : ℝ) - (vacuum i : ℝ))) =
      ((S.filter fun i => 0 ≤ i).card : ℝ) -
        ((S.filter fun i => i < 0).card : ℝ) := by
  have hterm (i : ℤ) (hi : i ∈ S) :
      (((flipVacuum S i).toNat : ℤ) : ℝ) - (vacuum i : ℝ) =
        if 0 ≤ i then 1 else -1 := by
    by_cases h : 0 ≤ i
    · have hn : ¬ i < 0 := not_lt_of_ge h
      simp [flipVacuum, vacuumBool, vacuum, hi, h, hn]
    · have hn : i < 0 := lt_of_not_ge h
      simp [flipVacuum, vacuumBool, vacuum, hi, h, hn]
  have hpos : ((S.filter fun i => 0 ≤ i).card : ℝ) =
      ∑ i ∈ S, if 0 ≤ i then (1 : ℝ) else 0 := by
    rw [Finset.card_filter]
    push_cast
    rfl
  have hneg : ((S.filter fun i => i < 0).card : ℝ) =
      ∑ i ∈ S, if i < 0 then (1 : ℝ) else 0 := by
    rw [Finset.card_filter]
    push_cast
    rfl
  calc
    _ = ∑ i ∈ S, ((((flipVacuum S i).toNat : ℤ) : ℝ) - (vacuum i : ℝ)) := by
      exact (Finset.sum_subset (f := fun i => (((flipVacuum S i).toNat : ℤ) : ℝ) -
        (vacuum i : ℝ)) hSB (by
          intro i hiB hiS
          simp [flipVacuum, vacuum, hiS, ← vacuum_eq_vacuumBool_toNat])).symm
    _ = ∑ i ∈ S, if 0 ≤ i then (1 : ℝ) else -1 := by
      exact Finset.sum_congr rfl (fun i hi => hterm i hi)
    _ = (∑ i ∈ S, if 0 ≤ i then (1 : ℝ) else 0) -
        ∑ i ∈ S, if i < 0 then (1 : ℝ) else 0 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : 0 ≤ i
      · have hn : ¬ i < 0 := not_lt_of_ge h
        simp [h, hn]
      · have hn : i < 0 := lt_of_not_ge h
        simp [h, hn]
    _ = _ := by rw [hpos, hneg]

/-- A symmetric support box containing a finite defect set. -/
noncomputable def defectSupportBoxSize (S : Finset ℤ) : ℕ :=
  S.sup (fun i => i.natAbs) + 1

lemma subset_supportBox_defectSupportBoxSize (S : Finset ℤ) :
    S ⊆ supportBox (defectSupportBoxSize S) := by
  intro i hi
  have hle : i.natAbs ≤ S.sup (fun j => j.natAbs) := Finset.le_sup hi
  have hlt : i.natAbs < defectSupportBoxSize S := by
    unfold defectSupportBoxSize
    omega
  have hltZ : (i.natAbs : ℤ) < (defectSupportBoxSize S : ℤ) := by exact_mod_cast hlt
  have hc := Int.natAbs_eq i
  simp only [supportBox, Finset.mem_Icc]
  rcases hc with h | h <;> omega

/-- The finite ordinary Maya configuration obtained by flipping a balanced
finite set of vacuum sites. -/
noncomputable def balancedMayaConfiguration (S : Finset ℤ) (hS : MayaSignBalanced S) :
    FiniteMayaConfiguration (defectSupportBoxSize S) where
  word i := ((flipVacuum S i).toNat : ℤ)
  binary i := by
    cases flipVacuum S i <;> simp
  vacuum_outside i hi := by
    have hiS : i ∉ S := fun h => hi (subset_supportBox_defectSupportBoxSize S h)
    simp [flipVacuum, hiS, ← vacuum_eq_vacuumBool_toNat]
  zero_charge := by
    have hsum := sum_flipVacuum_sub_vacuum S (supportBox (defectSupportBoxSize S))
      (subset_supportBox_defectSupportBoxSize S)
    refine hsum.trans ?_
    unfold MayaSignBalanced at hS
    rw [hS]
    simp

/-- The diagram recovered from a sign-balanced finite defect set. -/
noncomputable def balancedMayaDiagram (S : Finset ℤ) (hS : MayaSignBalanced S) : YoungDiagram :=
  finiteMayaDiagram (balancedMayaConfiguration S hS)

/-- Its Boolean Maya configuration is exactly the flipped vacuum. -/
theorem mayaBool_balancedMayaDiagram (S : Finset ℤ) (hS : MayaSignBalanced S) :
    mayaBool (balancedMayaDiagram S hS) = flipVacuum S := by
  funext i
  have h := eta_finiteMayaDiagram (balancedMayaConfiguration S hS) i
  change eta (balancedMayaDiagram S hS) i = ((flipVacuum S i).toNat : ℤ) at h
  rw [eta_eq_mayaBool_toNat] at h
  cases hb : mayaBool (balancedMayaDiagram S hS) i <;>
    cases hf : flipVacuum S i <;> simp_all

/-- Its modified-Frobenius defect set is exactly the given balanced set. -/
theorem mayaDefectSites_balancedMayaDiagram (S : Finset ℤ) (hS : MayaSignBalanced S) :
    mayaDefectSites (balancedMayaDiagram S hS) = S := by
  ext i
  rw [mem_mayaDefectSites_iff_mayaBool_ne, mayaBool_balancedMayaDiagram]
  by_cases hi : i ∈ S <;> simp [flipVacuum, hi]

/-- Every sign-balanced finite set is in the range of the ranked Maya defect
map. -/
theorem exists_rankedMayaDefects_eq_of_mayaSignBalanced
    (S : Finset ℤ) (hS : MayaSignBalanced S) :
    ∃ Λ : AllYoungDiagrams, rankedMayaDefects Λ = S := by
  let μ := balancedMayaDiagram S hS
  let ν : YoungDiagramOf μ.card := ⟨μ, rfl⟩
  refine ⟨⟨μ.card, ν⟩, ?_⟩
  exact mayaDefectSites_balancedMayaDiagram S hS

end LargestTypicalDegrees
