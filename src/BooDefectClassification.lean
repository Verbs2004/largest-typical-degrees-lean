import FrobeniusDiagram
import BooFiniteLEnsemble
import PlancherelMayaLaw

/-!
# Classification of BOO charge-zero finite site sets

A finite integer set with equally many nonnegative and negative sites is the
Maya defect set of a unique Young diagram.  Existence is by Frobenius
coordinates; uniqueness follows from the global vacuum-defect description.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees

open Concentration

/-- Nonnegative integer sites represented as natural Frobenius arms. -/
noncomputable def mayaArmSites (S : Finset ℤ) : Finset ℕ :=
  (S.filter fun i => 0 ≤ i).image Int.toNat

/-- Negative integer sites represented as natural Frobenius legs. -/
noncomputable def mayaLegSites (S : Finset ℤ) : Finset ℕ :=
  (S.filter fun i => ¬ 0 ≤ i).image (fun i => (-i - 1).toNat)

lemma card_mayaArmSites (S : Finset ℤ) :
    (mayaArmSites S).card = (S.filter fun i => 0 ≤ i).card := by
  unfold mayaArmSites
  apply Finset.card_image_iff.mpr
  intro x hx y hy hxy
  simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
  have hxx := Int.toNat_of_nonneg hx.2
  have hyy := Int.toNat_of_nonneg hy.2
  omega

lemma card_mayaLegSites (S : Finset ℤ) :
    (mayaLegSites S).card = (S.filter fun i => ¬ 0 ≤ i).card := by
  unfold mayaLegSites
  apply Finset.card_image_iff.mpr
  intro x hx y hy hxy
  simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
  change (-x - 1).toNat = (-y - 1).toNat at hxy
  have hxx : ((-x - 1).toNat : ℤ) = -x - 1 := Int.toNat_of_nonneg (by omega)
  have hyy : ((-y - 1).toNat : ℤ) = -y - 1 := Int.toNat_of_nonneg (by omega)
  omega

lemma mem_mayaArmSites {S : Finset ℤ} {i : ℤ} (hiS : i ∈ S) (hi : 0 ≤ i) :
    i.toNat ∈ mayaArmSites S := by
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, hi⟩, rfl⟩

lemma mem_mayaLegSites {S : Finset ℤ} {i : ℤ} (hiS : i ∈ S) (hi : ¬ 0 ≤ i) :
    (-i - 1).toNat ∈ mayaLegSites S := by
  exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, hi⟩, rfl⟩

lemma exists_mem_of_mem_mayaArmSites {S : Finset ℤ} {a : ℕ} (ha : a ∈ mayaArmSites S) :
    ∃ i ∈ S, 0 ≤ i ∧ i.toNat = a := by
  obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp ha
  exact ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2, hia⟩

lemma exists_mem_of_mem_mayaLegSites {S : Finset ℤ} {b : ℕ} (hb : b ∈ mayaLegSites S) :
    ∃ i ∈ S, ¬ 0 ≤ i ∧ (-i - 1).toNat = b := by
  obtain ⟨i, hi, hib⟩ := Finset.mem_image.mp hb
  exact ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2, hib⟩

/-- Reversed increasing enumeration is surjective onto a finite natural set. -/
lemma exists_orderEmbOfFin_rev_eq {E : Finset ℕ} {d : ℕ} {h : E.card = d}
    {x : ℕ} (hx : x ∈ E) : ∃ i : Fin d, E.orderEmbOfFin h (Fin.rev i) = x := by
  let y : E := ⟨x, hx⟩
  let i := Fin.rev ((E.orderIsoOfFin h).symm y)
  refine ⟨i, ?_⟩
  change E.orderEmbOfFin h (Fin.rev (Fin.rev ((E.orderIsoOfFin h).symm y))) = x
  rw [Fin.rev_rev]
  exact congrArg Subtype.val ((E.orderIsoOfFin h).apply_symm_apply y)

/-- Strictly decreasing arm enumeration of a finite set. -/
noncomputable def mayaArms (S : Finset ℤ) : Fin (mayaArmSites S).card → ℕ :=
  fun i => (mayaArmSites S).orderEmbOfFin rfl (Fin.rev i)

lemma strictAnti_mayaArms (S : Finset ℤ) : StrictAnti (mayaArms S) := by
  exact ((mayaArmSites S).orderEmbOfFin rfl).strictMono.comp_strictAnti Fin.rev_strictAnti

/-- Strictly decreasing leg enumeration of a finite set. -/
noncomputable def mayaLegs (S : Finset ℤ) {d : ℕ} (h : (mayaLegSites S).card = d) :
    Fin d → ℕ := fun i => (mayaLegSites S).orderEmbOfFin h (Fin.rev i)

lemma strictAnti_mayaLegs (S : Finset ℤ) {d : ℕ} (h : (mayaLegSites S).card = d) :
    StrictAnti (mayaLegs S h) := by
  exact ((mayaLegSites S).orderEmbOfFin h).strictMono.comp_strictAnti Fin.rev_strictAnti

/-- **Existence of a Young diagram with prescribed charge-zero Maya defects.** -/
theorem exists_mayaDefectSites_eq_of_card_eq (S : Finset ℤ)
    (hcard : (mayaArmSites S).card = (mayaLegSites S).card) :
    ∃ μ : YoungDiagram, mayaDefectSites μ = S := by
  let d := (mayaArmSites S).card
  have hlegs : (mayaLegSites S).card = d := hcard.symm
  let a := mayaArms S
  let b := mayaLegs S hlegs
  have ha : StrictAnti a := strictAnti_mayaArms S
  have hb : StrictAnti b := strictAnti_mayaLegs S hlegs
  let μ := frobeniusDiagram a b ha hb
  have hd : durfeeSize μ = d := durfeeSize_frobeniusDiagram ha hb
  refine ⟨μ, ?_⟩
  ext i
  constructor
  · intro hi
    rcases mem_mayaDefectSites.mp hi with hβ | hγ
    · obtain ⟨r, hr, hri⟩ := hβ
      rw [hd] at hr
      have hβr := beta_frobeniusDiagram_of_lt ha hb hr
      have haMem : a ⟨r, hr⟩ ∈ mayaArmSites S := by
        exact (mayaArmSites S).orderEmbOfFin_mem rfl (Fin.rev ⟨r, hr⟩)
      obtain ⟨j, hjS, hj0, hja⟩ := exists_mem_of_mem_mayaArmSites haMem
      have hcast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
      have heq : i = j := by
        calc
          i = beta μ r := hri.symm
          _ = (a ⟨r, hr⟩ : ℤ) := hβr
          _ = (j.toNat : ℤ) := by rw [hja]
          _ = j := hcast
      rw [heq]
      exact hjS
    · obtain ⟨c, hc, hci⟩ := hγ
      rw [hd] at hc
      have hγc := gamma_frobeniusDiagram_of_lt ha hb hc
      have hbMem : b ⟨c, hc⟩ ∈ mayaLegSites S := by
        exact (mayaLegSites S).orderEmbOfFin_mem hlegs (Fin.rev ⟨c, hc⟩)
      obtain ⟨j, hjS, hj0, hjb⟩ := exists_mem_of_mem_mayaLegSites hbMem
      have hcast : ((-j - 1).toNat : ℤ) = -j - 1 := Int.toNat_of_nonneg (by omega)
      have heq : i = j := by
        calc
          i = gamma μ c := hci.symm
          _ = -(b ⟨c, hc⟩ : ℤ) - 1 := hγc
          _ = -(((-j - 1).toNat : ℤ)) - 1 := by rw [hjb]
          _ = j := by rw [hcast]; ring
      rw [heq]
      exact hjS
  · intro hiS
    by_cases hi : 0 ≤ i
    · have haMem : i.toNat ∈ mayaArmSites S := mem_mayaArmSites hiS hi
      obtain ⟨r, hr⟩ := exists_orderEmbOfFin_rev_eq
        (E := mayaArmSites S) (d := (mayaArmSites S).card) (h := rfl) haMem
      apply mem_mayaDefectSites.mpr
      apply Or.inl
      refine ⟨r.1, ?_, ?_⟩
      · rw [hd]
        exact r.2
      · rw [beta_frobeniusDiagram_of_lt ha hb r.2]
        dsimp [a, mayaArms]
        rw [hr, Int.toNat_of_nonneg hi]
    · have hbMem : (-i - 1).toNat ∈ mayaLegSites S := mem_mayaLegSites hiS hi
      obtain ⟨c, hc⟩ := exists_orderEmbOfFin_rev_eq
        (E := mayaLegSites S) (d := d) (h := hlegs) hbMem
      apply mem_mayaDefectSites.mpr
      apply Or.inr
      refine ⟨c.1, ?_, ?_⟩
      · rw [hd]
        exact c.2
      · rw [gamma_frobeniusDiagram_of_lt ha hb c.2]
        dsimp [b, mayaLegs]
        rw [hc]
        have hcast : ((-i - 1).toNat : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
        rw [hcast]
        ring

/-- Filter-cardinality form of the charge-zero Maya defect classification. -/
theorem exists_mayaDefectSites_eq_of_filter_card_eq (S : Finset ℤ)
    (hcard : (S.filter fun i => 0 ≤ i).card = (S.filter fun i => ¬ 0 ≤ i).card) :
    ∃ μ : YoungDiagram, mayaDefectSites μ = S := by
  apply exists_mayaDefectSites_eq_of_card_eq
  rw [card_mayaArmSites, card_mayaLegSites]
  exact hcard

/-- Globally, Maya defects are exactly the coordinates differing from vacuum. -/
lemma eta_ne_vacuum_iff_mem_mayaDefectSites (μ : YoungDiagram) (i : ℤ) :
    eta μ i ≠ vacuum i ↔ i ∈ mayaDefectSites μ := by
  constructor
  · intro h
    have hiBox : i ∈ siteBox μ.card := by
      by_contra hiBox
      exact h (eta_eq_vacuum_of_notMem_siteBox_card hiBox)
    rw [← filter_eta_ne_vacuum_eq_mayaDefectSites]
    exact Finset.mem_filter.mpr ⟨hiBox, h⟩
  · intro h
    rw [← filter_eta_ne_vacuum_eq_mayaDefectSites] at h
    exact (Finset.mem_filter.mp h).2

/-- Boolean form of the global Maya defect characterization. -/
lemma mayaBool_ne_vacuumBool_iff_mem_mayaDefectSites (μ : YoungDiagram) (i : ℤ) :
    PlancherelMaya.mayaBool μ i ≠ PlancherelMaya.vacuumBool i ↔ i ∈ mayaDefectSites μ := by
  have he := eta_ne_vacuum_iff_mem_mayaDefectSites μ i
  have hμ := PlancherelMaya.eta_eq_mayaBool_toNat μ i
  have hv := PlancherelMaya.vacuum_eq_vacuumBool_toNat i
  cases hmb : PlancherelMaya.mayaBool μ i <;>
    cases hvb : PlancherelMaya.vacuumBool i <;> simp_all

/-- Maya defect sets determine their Young diagram. -/
theorem mayaDefectSites_injective : Function.Injective mayaDefectSites := by
  intro μ ν h
  apply PlancherelMaya.mayaBool_injective
  funext i
  have hi : PlancherelMaya.mayaBool μ i ≠ PlancherelMaya.vacuumBool i ↔
      PlancherelMaya.mayaBool ν i ≠ PlancherelMaya.vacuumBool i := by
    rw [mayaBool_ne_vacuumBool_iff_mem_mayaDefectSites,
      mayaBool_ne_vacuumBool_iff_mem_mayaDefectSites, h]
  cases hμ : PlancherelMaya.mayaBool μ i <;>
    cases hν : PlancherelMaya.mayaBool ν i <;>
    cases hv : PlancherelMaya.vacuumBool i <;> simp_all

/-- Maya defects of a ranked Young diagram. -/
noncomputable def allMayaDefectSites (Λ : PlancherelMaya.AllYoungDiagrams) : Finset ℤ :=
  mayaDefectSites Λ.2.1

/-- Ranked diagrams are determined by their Maya defect sets. -/
theorem allMayaDefectSites_injective : Function.Injective allMayaDefectSites := by
  rintro ⟨n, μ⟩ ⟨m, ν⟩ h
  change mayaDefectSites μ.1 = mayaDefectSites ν.1 at h
  have hd : μ.1 = ν.1 := mayaDefectSites_injective h
  have hc : μ.1.card = ν.1.card := congrArg YoungDiagram.card hd
  have hn : n = m := μ.2.symm.trans (hc.trans ν.2)
  subst m
  have hμν : μ = ν := Subtype.ext hd
  subst ν
  rfl

/-- Cardinality of the nonnegative-site subtype. -/
lemma card_booNonnegativeSites (S : Finset ℤ) :
    Fintype.card (booNonnegativeSites S) = (S.filter fun i => 0 ≤ i).card := by
  let e : booNonnegativeSites S ≃ (S.filter fun i => 0 ≤ i) :=
    { toFun := fun i => ⟨i.1.1, Finset.mem_filter.mpr ⟨i.1.2, i.2⟩⟩
      invFun := fun i => ⟨⟨i.1, (Finset.mem_filter.mp i.2).1⟩,
        (Finset.mem_filter.mp i.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

/-- Cardinality of the negative-site subtype. -/
lemma card_booNegativeSites (S : Finset ℤ) :
    Fintype.card (booNegativeSites S) = (S.filter fun i => ¬ 0 ≤ i).card := by
  let e : booNegativeSites S ≃ (S.filter fun i => ¬ 0 ≤ i) :=
    { toFun := fun i => ⟨i.1.1, Finset.mem_filter.mpr ⟨i.1.2, i.2⟩⟩
      invFun := fun i => ⟨⟨i.1, (Finset.mem_filter.mp i.2).1⟩,
        (Finset.mem_filter.mp i.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

/-- Every nonzero BOO site minor comes from a Young-diagram Maya defect set. -/
theorem exists_mayaDefectSites_of_principalMinor_ne_zero (t : ℝ) (S : Finset ℤ)
    (h : principalMinor (booLSiteMatrix t) S ≠ 0) :
    ∃ μ : YoungDiagram, mayaDefectSites μ = S := by
  apply exists_mayaDefectSites_eq_of_filter_card_eq
  have hc : Fintype.card (booNonnegativeSites S) = Fintype.card (booNegativeSites S) := by
    by_contra hn
    exact h (principalMinor_booLSite_eq_zero_of_card_ne t S hn)
  rw [← card_booNonnegativeSites, ← card_booNegativeSites]
  exact hc

end LargestTypicalDegrees
