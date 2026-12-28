import SymmetricFDRep

/-!
# Character tables for subsingleton groups

This gives actual `RealCharacterTable` instances for `Sym 0` and `Sym 1` and
checks the general constructors in a concrete case.  It is not a construction
for arbitrary symmetric groups.
-/

namespace LargestTypicalDegrees

open scoped BigOperators Classical
open Finset

/-- The group cardinality of a finite subsingleton group is one. -/
theorem natCard_of_subsingleton (G : Type*) [Group G] [Fintype G] [Subsingleton G] :
    Nat.card G = 1 :=
  Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩

/-- A subsingleton group has exactly one conjugacy class. -/
theorem natCard_conjClasses_of_subsingleton
    (G : Type*) [Group G] [Fintype G] [Subsingleton G] :
    Nat.card (ConjClasses G) = 1 := by
  let _ : Subsingleton (ConjClasses G) := ⟨by
    intro C D
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective C
    obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective D
    have hxy : x = y := Subsingleton.elim _ _
    rw [hxy]⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩

/-- The one-character input for a finite subsingleton group. -/
noncomputable def trivialGroupInput (G : Type*) [Group G] [Fintype G] [Subsingleton G] :
    RealCharacterTableInput G where
  Index := Unit
  degree := fun _ => 1
  char := fun _ _ => 1
  coeff := fun _ _ _ => 1
  degree_pos := by intros; norm_num
  char_one := by intros; norm_num
  char_isConj := by intros; rfl
  row := by
    intro a b
    cases a
    cases b
    simp [Nat.card_eq_fintype_card]
  card_eq := by
    rw [natCard_conjClasses_of_subsingleton]
    exact natCard_of_subsingleton Unit
  coeff_eq := by
    intro a b c
    cases a
    cases b
    cases c
    simp [Nat.card_eq_fintype_card]

/-- Every finite subsingleton group has the expected one-character table. -/
noncomputable def trivialGroupRealCharacterTable
    (G : Type*) [Group G] [Fintype G] [Subsingleton G] : RealCharacterTable G :=
  (trivialGroupInput G).toRealCharacterTable

/-- Actual character table for the symmetric group on zero letters. -/
noncomputable def symmetricGroupTable0 : RealCharacterTable (Sym 0) :=
  trivialGroupRealCharacterTable (Sym 0)

/-- Actual character table for the symmetric group on one letter. -/
noncomputable def symmetricGroupTable1 : RealCharacterTable (Sym 1) :=
  trivialGroupRealCharacterTable (Sym 1)

end LargestTypicalDegrees
