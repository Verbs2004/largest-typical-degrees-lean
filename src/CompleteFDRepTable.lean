import SymmetricFDRep
import CharacterReality

/-!
# Real character tables from complete families of simple representations

This refines the Phase 2 `SymmetricFDRepData` interface.  Real-valuedness is
proved from ambivalence, and the Kronecker coefficients are defined as
dimensions of invariant spaces of triple tensor representations.  Thus their
integrality and the character-average formula are not additional assumptions.
-/

namespace LargestTypicalDegrees

open CategoryTheory
open scoped BigOperators Classical MonoidalCategory
open Finset

/-- A complete finite family of pairwise nonisomorphic simple complex
representations, with the standard class-count condition. -/
structure CompleteFDRepData (G : Type*) [Group G] [Fintype G] where
  Index : Type*
  [fintypeIndex : Fintype Index]
  rep : Index → FDRep ℂ G
  [simple : ∀ a, CategoryTheory.Simple (rep a)]
  iso_iff : ∀ a b, Nonempty (rep a ≅ rep b) ↔ a = b
  card_eq : Nat.card Index = Nat.card (ConjClasses G)

/-- A finite group is ambivalent when every element is conjugate to its
inverse. -/
def Ambivalent (G : Type*) [Group G] : Prop := ∀ x : G, IsConj x⁻¹ x

namespace CompleteFDRepData

variable {G : Type*} [Group G] [Fintype G]
variable (D : CompleteFDRepData G) (hG : Ambivalent G)

local instance instFintypeCompleteFDRepTable : Fintype D.Index := D.fintypeIndex
local instance instSimpleCompleteFDRepTable (a : D.Index) :
    CategoryTheory.Simple (D.rep a) := D.simple a

include hG

/-- Ambivalence makes every character value invariant under inversion. -/
theorem character_inv (a : D.Index) (x : G) :
    (D.rep a).character x⁻¹ = (D.rep a).character x :=
  fdRep_char_isConj (D.rep a) (hG x)

/-- Ambivalent finite groups have real-valued complex characters. -/
theorem char_real (a : D.Index) (x : G) : ((D.rep a).character x).im = 0 :=
  fdRep_character_im_eq_zero_of_isConj_inv (D.rep a) (hG x)

/-- A real character value coerces back to the original complex value. -/
theorem ofReal_re_character (a : D.Index) (x : G) :
    (((D.rep a).character x).re : ℂ) = (D.rep a).character x := by
  apply Complex.ext <;> simp [D.char_real hG]

/-- Real first orthogonality follows from Mathlib's complex orthogonality. -/
theorem row (a b : D.Index) :
    (Nat.card G : ℝ)⁻¹ * ∑ x : G,
      ((D.rep a).character x).re * ((D.rep b).character x).re =
    if a = b then 1 else 0 := by
  have h := FDRep.char_orthonormal (D.rep a) (D.rep b)
  simp_rw [D.character_inv hG] at h
  rw [D.iso_iff] at h
  apply Complex.ofReal_injective
  push_cast
  simp_rw [D.ofReal_re_character hG]
  by_cases hab : a = b
  · simp only [if_pos hab, Complex.ofReal_one]
    simpa only [if_pos hab] using h
  · simp only [if_neg hab, Complex.ofReal_zero]
    simpa only [if_neg hab] using h

/-- The triple tensor representation. -/
noncomputable def tripleRep (a b c : D.Index) : FDRep ℂ G :=
  (D.rep a ⊗ D.rep b) ⊗ D.rep c

/-- Its dimension of invariants is a natural Kronecker coefficient. -/
noncomputable def coeff (a b c : D.Index) : ℕ :=
  Module.finrank ℂ (Representation.invariants (D.tripleRep a b c).ρ)

@[simp] theorem character_tripleRep (a b c : D.Index) (x : G) :
    (D.tripleRep a b c).character x =
      (D.rep a).character x * (D.rep b).character x * (D.rep c).character x := by
  simp [tripleRep, FDRep.char_tensor]

/-- The invariant-dimension coefficient has exactly the required character
average.  No separate tensor-decomposition or integrality theorem is needed. -/
theorem coeff_eq (a b c : D.Index) : (D.coeff a b c : ℝ) =
    (Nat.card G : ℝ)⁻¹ * ∑ x : G,
      ((D.rep a).character x).re * ((D.rep b).character x).re *
        ((D.rep c).character x).re := by
  have h := FDRep.average_char_eq_finrank_invariants (D.tripleRep a b c)
  simp_rw [D.character_tripleRep hG] at h
  apply Complex.ofReal_injective
  push_cast
  simp_rw [D.ofReal_re_character hG]
  simpa only [coeff, Nat.cast_ofNat] using h.symm

/-- Package a complete simple family as the input to the proved real character
table constructor. -/
noncomputable def toInput : RealCharacterTableInput G where
  Index := D.Index
  fintypeIndex := D.fintypeIndex
  degree := fun a => Module.finrank ℂ (D.rep a)
  char := fun a x => ((D.rep a).character x).re
  coeff := D.coeff
  degree_pos := fun a => fdRep_finrank_pos_of_simple (D.rep a)
  char_one := by
    intro a
    rw [FDRep.char_one]
    simp
  char_isConj := by
    intro a x y hxy
    exact congrArg Complex.re (fdRep_char_isConj (D.rep a) hxy)
  row := D.row hG
  card_eq := D.card_eq
  coeff_eq := D.coeff_eq hG

/-- A complete simple family for an ambivalent finite group yields a genuine
real character table, including product expansion and regular/column
identities. -/
noncomputable def toRealCharacterTable : RealCharacterTable G :=
  (D.toInput hG).toRealCharacterTable

/-- The regular-character identity of the constructed table. -/
theorem regular (x : G) :
    ∑ a : D.Index, ((Module.finrank ℂ (D.rep a) : ℕ) : ℝ) *
        ((D.rep a).character x).re =
      if x = 1 then (Nat.card G : ℝ) else 0 := by
  exact (D.toRealCharacterTable hG).regular x

/-- Column orthogonality of the constructed table. -/
theorem column (x y : G) :
    ∑ a : D.Index, ((D.rep a).character x).re * ((D.rep a).character y).re =
      if IsConj x y then
        (Nat.card (MulAction.stabilizer (ConjAct G) x) : ℝ)
      else 0 := by
  exact (D.toRealCharacterTable hG).column x y

end CompleteFDRepData

/-- Symmetric groups are ambivalent. -/
theorem ambivalent_sym (n : ℕ) : Ambivalent (Sym n) :=
  fun x => sym_isConj_inv x

/-- The remaining representation-theoretic input for `Sym n` is precisely a
complete simple family and its class count.  Everything else in the real
character table is proved. -/
noncomputable def symmetricTableOfCompleteFDRepData {n : ℕ}
    (D : CompleteFDRepData (Sym n)) : RealCharacterTable (Sym n) :=
  D.toRealCharacterTable (ambivalent_sym n)

end LargestTypicalDegrees
