import ClassMoments
import CycleTypeBounds

/-!
# Conjugacy classes of the symmetric group by support
-/

namespace LargestTypicalDegrees

open scoped BigOperators Nat Classical
open Finset

/-- The symmetric group on `n` letters. -/
abbrev Sym (n : ℕ) := Equiv.Perm (Fin n)

/-- A chosen representative of a conjugacy class. -/
noncomputable def classRep {n : ℕ} (C : ConjClasses (Sym n)) : Sym n := Quotient.out C

@[simp] theorem mk_classRep {n : ℕ} (C : ConjClasses (Sym n)) :
    ConjClasses.mk (classRep C) = C := Quotient.out_eq' C

/-- Non-one cycle type of a conjugacy class representative. -/
noncomputable def classCycleType {n : ℕ} (C : ConjClasses (Sym n)) : Multiset ℕ :=
  (classRep C).cycleType

/-- Number of moved points in a conjugacy class. -/
noncomputable def classSupport {n : ℕ} (C : ConjClasses (Sym n)) : ℕ :=
  (classCycleType C).sum

@[simp] theorem classSupport_eq {n : ℕ} (C : ConjClasses (Sym n)) :
    classSupport C = (classRep C).support.card := by
  exact Equiv.Perm.sum_cycleType (classRep C)

theorem classSupport_le {n : ℕ} (C : ConjClasses (Sym n)) : classSupport C ≤ n := by
  change (classRep C).cycleType.sum ≤ n
  simpa only [Fintype.card_fin] using Equiv.Perm.sum_cycleType_le (classRep C)

/-- The non-fixed-point centralizer factor attached to a cycle type. -/
def nonfixedCentralizer (τ : Multiset ℕ) : ℕ :=
  τ.prod * ∏ a ∈ τ.toFinset, (τ.count a)!

@[simp] theorem classCycleType_two_le {n : ℕ} {C : ConjClasses (Sym n)}
    {a : ℕ} (ha : a ∈ classCycleType C) : 2 ≤ a :=
  Equiv.Perm.two_le_of_mem_cycleType ha

theorem nonfixedCentralizer_pos (τ : Multiset ℕ) (hτ : ∀ a ∈ τ, 2 ≤ a) :
    0 < nonfixedCentralizer τ := by
  unfold nonfixedCentralizer
  apply Nat.mul_pos
  · exact Multiset.prod_pos fun a ha => zero_lt_two.trans_le (hτ a ha)
  · exact Nat.prod_factorial_pos _ _

/-- Orbit--stabilizer written with the non-fixed-point centralizer factor. -/
theorem permClassCard_mul {n : ℕ} (C : ConjClasses (Sym n)) :
    (RealCharacterTable.classCard C) *
        (((n - classSupport C)! : ℝ) * (nonfixedCentralizer (classCycleType C) : ℝ)) =
      (n ! : ℝ) := by
  have hc : C.carrier = {g : Sym n | IsConj (classRep C) g} := by
    calc
      C.carrier = (ConjClasses.mk (classRep C)).carrier :=
        congrArg ConjClasses.carrier (mk_classRep C).symm
      _ = _ := rfl
  have hcard : RealCharacterTable.classCard C =
      (Nat.card {g : Sym n | IsConj (classRep C) g} : ℝ) := by
    unfold RealCharacterTable.classCard
    rw [hc]
  rw [hcard]
  have h := Equiv.Perm.card_isConj_mul_eq (classRep C)
  have hcast := congrArg (fun k : ℕ => (k : ℝ)) h
  simpa only [Fintype.card_fin, classSupport, classCycleType, nonfixedCentralizer,
    Nat.cast_mul, mul_assoc] using hcast

/-- Exact inverse class size `|C|⁻¹ = z_τ / (n)_s`. -/
theorem permClassCard_inv {n : ℕ} (C : ConjClasses (Sym n)) :
    (RealCharacterTable.classCard C)⁻¹ =
      (nonfixedCentralizer (classCycleType C) : ℝ) /
        (n.descFactorial (classSupport C) : ℝ) := by
  let s := classSupport C
  let z := (nonfixedCentralizer (classCycleType C) : ℝ)
  let A := RealCharacterTable.classCard C
  let B : ℝ := ((n - s)! : ℝ)
  let D : ℝ := (n.descFactorial s : ℝ)
  have hs : s ≤ n := classSupport_le C
  have hA : A ≠ 0 := ne_of_gt (RealCharacterTable.classCard_pos C)
  have hB : B ≠ 0 := by
    dsimp [B]
    exact_mod_cast (Nat.factorial_ne_zero (n - s))
  have hD : D ≠ 0 := by
    dsimp [D]
    exact_mod_cast (Nat.descFactorial_pos.mpr hs).ne'
  have h₁ : A * (B * z) = (n ! : ℝ) := permClassCard_mul C
  have h₂ : B * D = (n ! : ℝ) := by
    dsimp [B, D, s]
    exact_mod_cast (Nat.factorial_mul_descFactorial hs)
  have hAZ : A * z = D := by
    apply mul_left_cancel₀ hB
    rw [h₂, ← h₁]
    ring
  change A⁻¹ = z / D
  field_simp [hA, hD]
  nlinarith

/-- A cycle type as a partition of its support. -/
noncomputable def cyclePartition {n : ℕ} (C : ConjClasses (Sym n)) :
    (classSupport C).Partition where
  parts := classCycleType C
  parts_pos ha := zero_lt_two.trans_le (classCycleType_two_le ha)
  parts_sum := rfl

/-- Transport the cycle partition to a specified support. -/
noncomputable def cyclePartitionOfSupport {n s : ℕ} {C : ConjClasses (Sym n)}
    (h : classSupport C = s) : s.Partition :=
  h ▸ cyclePartition C

@[simp] theorem parts_cyclePartitionOfSupport {n s : ℕ} {C : ConjClasses (Sym n)}
    (h : classSupport C = s) : (cyclePartitionOfSupport h).parts = classCycleType C := by
  subst s
  rfl

/-- Classes with a specified support. -/
noncomputable def supportFiber (n s : ℕ) [Fintype (ConjClasses (Sym n))] :
    Finset (ConjClasses (Sym n)) :=
  Finset.univ.filter fun C => classSupport C = s

/-- Cycle type gives an injection from a support fiber to partitions of its
support. -/
theorem cyclePartitionOfSupport_injective {n s : ℕ} [Fintype (ConjClasses (Sym n))] :
    Function.Injective (fun C : supportFiber n s =>
      cyclePartitionOfSupport (Finset.mem_filter.mp C.2).2) := by
  intro C D hCD
  apply Subtype.ext
  have hp : classCycleType C.1 = classCycleType D.1 := by
    have h := congrArg Nat.Partition.parts hCD
    simpa only [parts_cyclePartitionOfSupport] using h
  have hconj : IsConj (classRep C.1) (classRep D.1) :=
    Equiv.Perm.isConj_of_cycleType_eq hp
  have hmk : ConjClasses.mk (classRep C.1) = ConjClasses.mk (classRep D.1) :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr hconj
  exact (mk_classRep C.1).symm.trans (hmk.trans (mk_classRep D.1))

/-- At most `2^s` conjugacy classes have support `s`. -/
theorem card_supportFiber_le (n s : ℕ) [Fintype (ConjClasses (Sym n))] :
    (supportFiber n s).card ≤ 2 ^ s := by
  calc
    (supportFiber n s).card = Fintype.card (supportFiber n s) := by
      rw [Fintype.card_coe]
    _ ≤ Fintype.card s.Partition :=
      Fintype.card_le_of_injective _ cyclePartitionOfSupport_injective
    _ ≤ 2 ^ s := card_partition_le_two_pow s

theorem classSupport_eq_zero_iff {n : ℕ} (C : ConjClasses (Sym n)) :
    classSupport C = 0 ↔ C = 1 := by
  rw [classSupport_eq]
  constructor
  · intro h
    have hr : classRep C = 1 := Equiv.Perm.card_support_eq_zero.mp h
    rw [← mk_classRep C, hr]
    rfl
  · intro h
    subst C
    have hr : classRep (1 : ConjClasses (Sym n)) = 1 := by
      have hm : ConjClasses.mk (classRep (1 : ConjClasses (Sym n))) =
          ConjClasses.mk (1 : Sym n) := by
        rw [← ConjClasses.one_eq_mk_one]
        exact mk_classRep (1 : ConjClasses (Sym n))
      exact isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hm)
    rw [hr]
    simp

theorem two_le_classSupport_of_ne_one {n : ℕ} {C : ConjClasses (Sym n)}
    (hC : C ≠ 1) : 2 ≤ classSupport C := by
  rw [classSupport_eq]
  apply Equiv.Perm.two_le_card_support_of_ne_one
  intro hr
  apply hC
  rw [← mk_classRep C, hr]
  rfl

end LargestTypicalDegrees
