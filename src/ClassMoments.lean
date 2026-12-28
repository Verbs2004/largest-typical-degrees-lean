import Kronecker

/-!
# Conjugacy-class form of the Kronecker second moment

Orbit--stabilizer and fiberwise finite sums turn the character pair sum into
`∑ C, |C|⁻¹`.  Subtracting the identity class gives the exact centered moment.
-/

namespace LargestTypicalDegrees

open scoped BigOperators Classical
open Finset

namespace RealCharacterTable

variable {G : Type*} [Group G] [Fintype G]
variable (T : RealCharacterTable G)

/-- Real cardinality of a conjugacy class. -/
noncomputable def classCard (C : ConjClasses G) : ℝ := (Nat.card C.carrier : ℝ)

theorem classCard_pos (C : ConjClasses G) : 0 < classCard C := by
  obtain ⟨x, rfl⟩ := C.exists_rep
  have : Nonempty (ConjClasses.mk x).carrier :=
    ⟨⟨x, ConjClasses.mem_carrier_mk⟩⟩
  unfold classCard
  exact_mod_cast Nat.card_pos

omit [Fintype G] in
/-- Orbit--stabilizer in the conjugacy-class form used below. -/
theorem classCard_mul_centralizer (x : G) :
    classCard (ConjClasses.mk x) * (centralizerSize (G := G)) x =
      (Nat.card G : ℝ) := by
  have hnat : Nat.card (ConjClasses.mk x).carrier *
      Nat.card (MulAction.stabilizer (ConjAct G) x) = Nat.card G := by
    have h := MulAction.orbitProdStabilizerEquivGroup (ConjAct G) x
    have hc : Nat.card (MulAction.orbit (ConjAct G) x ×
        MulAction.stabilizer (ConjAct G) x) = Nat.card (ConjAct G) :=
      Nat.card_congr h
    have hG : Nat.card (ConjAct G) = Nat.card G :=
      Nat.card_congr (ConjAct.ofConjAct (G := G)).toEquiv
    have horbit : Nat.card (MulAction.orbit (ConjAct G) x) =
        Nat.card (ConjClasses.mk x).carrier :=
      congrArg (fun s : Set G => Nat.card s) (ConjAct.orbit_eq_carrier_conjClasses x)
    rw [Nat.card_prod, horbit, hG] at hc
    exact hc
  unfold classCard centralizerSize
  have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
  rw [Nat.cast_mul] at hcast
  exact hcast

private theorem card_class_fiber (C : ConjClasses G) :
    (Finset.univ.filter fun x : G => ConjClasses.mk x = C).card =
      Nat.card C.carrier := by
  have hset : (Finset.univ.filter fun x : G => ConjClasses.mk x = C) =
      C.carrier.toFinset := by
    ext x
    simp [ConjClasses.mem_carrier_iff_mk_eq]
  rw [hset, Set.toFinset_card, Nat.card_eq_fintype_card]

/-- Collecting a conjugacy-indicator sum into class fibers. -/
private theorem conjugacy_pair_sum_fiber (z : G → ℝ) :
    (∑ x, ∑ y, if IsConj x y then z x else 0) =
      ∑ C : ConjClasses G, ∑ x ∈ Finset.univ.filter (fun x => ConjClasses.mk x = C),
        classCard C * z x := by
  rw [← Finset.sum_fiberwise Finset.univ ConjClasses.mk
    (fun x => ∑ y, if IsConj x y then z x else 0)]
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro x hx
  have hxC : ConjClasses.mk x = C := (Finset.mem_filter.mp hx).2
  rw [← Finset.sum_filter]
  have hset : (Finset.univ.filter fun y : G => IsConj x y) = C.carrier.toFinset := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      ConjClasses.mem_carrier_iff_mk_eq]
    constructor
    · intro hxy
      exact (ConjClasses.mk_eq_mk_iff_isConj.mpr hxy.symm).trans hxC
    · intro hy
      exact (ConjClasses.mk_eq_mk_iff_isConj.mp (hy.trans hxC.symm)).symm
  rw [hset]
  simp [classCard, Set.toFinset_card, nsmul_eq_mul]

private theorem class_fiber_centralizer_cube (C : ConjClasses G) :
    (∑ x ∈ Finset.univ.filter (fun x : G => ConjClasses.mk x = C),
        classCard C * (centralizerSize (G := G)) x ^ 3) =
      (Nat.card G : ℝ) ^ 3 * (classCard C)⁻¹ := by
  have hterm (x : G) (hx : x ∈ Finset.univ.filter (fun x : G => ConjClasses.mk x = C)) :
      classCard C * (centralizerSize (G := G)) x ^ 3 =
        (Nat.card G : ℝ) ^ 3 / (classCard C) ^ 2 := by
    have hxC : ConjClasses.mk x = C := (Finset.mem_filter.mp hx).2
    have hrel := classCard_mul_centralizer (G := G) x
    rw [hxC] at hrel
    have hz : (centralizerSize (G := G)) x =
        (Nat.card G : ℝ) / classCard C := by
      apply (eq_div_iff_mul_eq (ne_of_gt (classCard_pos C))).2
      rw [mul_comm]
      exact hrel
    rw [hz]
    field_simp [ne_of_gt (classCard_pos C)]
  calc
    _ = ∑ _x ∈ Finset.univ.filter (fun x : G => ConjClasses.mk x = C),
        (Nat.card G : ℝ) ^ 3 / (classCard C) ^ 2 := by
      apply Finset.sum_congr rfl
      exact hterm
    _ = (Nat.card C.carrier : ℝ) *
        ((Nat.card G : ℝ) ^ 3 / (classCard C) ^ 2) := by
      simp [card_class_fiber, nsmul_eq_mul]
    _ = (Nat.card G : ℝ) ^ 3 * (classCard C)⁻¹ := by
      unfold classCard
      field_simp
  
/-- The centralizer-weighted conjugacy pair sum. -/
theorem conjugacy_centralizer_pair_sum :
    (∑ x, ∑ y, if IsConj x y then (centralizerSize (G := G)) x ^ 3 else 0) =
      (Nat.card G : ℝ) ^ 3 * ∑ C : ConjClasses G, (classCard C)⁻¹ := by
  rw [conjugacy_pair_sum_fiber]
  simp_rw [class_fiber_centralizer_cube]
  rw [Finset.mul_sum]

/-- Exact second moment as a sum of inverse conjugacy-class sizes. -/
theorem secondMoment_eq_class_sum : T.secondMoment =
    ∑ C : ConjClasses G, (classCard C)⁻¹ := by
  rw [T.secondMoment_eq_conjugacy_pair, conjugacy_centralizer_pair_sum]
  have hN : (Nat.card G : ℝ) ≠ 0 := ne_of_gt (groupCard_pos (G := G))
  field_simp

omit [Fintype G] in
@[simp] theorem classCard_one : classCard (1 : ConjClasses G) = 1 := by
  have hset : (1 : ConjClasses G).carrier = {1} := by
    ext x
    rw [ConjClasses.one_eq_mk_one, ConjClasses.mem_carrier_iff_mk_eq,
      ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left]
    rfl
  unfold classCard
  rw [hset]
  simp

/-- Exact centered second moment, with the identity class removed. -/
theorem ratioCenteredSqExpectation_eq_nonidentity_class_sum :
    T.ratioCenteredSqExpectation =
      ∑ C ∈ Finset.univ.erase (1 : ConjClasses G), (classCard C)⁻¹ := by
  rw [T.ratioCenteredSqExpectation_eq_secondMoment_sub_one,
    T.secondMoment_eq_class_sum]
  have hsum := Finset.sum_erase_add Finset.univ
    (fun C : ConjClasses G => (classCard C)⁻¹) (Finset.mem_univ 1)
  rw [classCard_one, inv_one] at hsum
  linarith

end RealCharacterTable

end LargestTypicalDegrees
