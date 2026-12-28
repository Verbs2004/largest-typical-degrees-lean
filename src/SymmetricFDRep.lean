import RealCharacterTableConstructor
import SymmetricClasses

/-!
# Real character tables from finite-dimensional symmetric-group representations

The representation-theoretic input is a complete set of pairwise nonisomorphic
simple complex `FDRep`s whose characters are real-valued.  The coefficient
field records integrality of the triple averages.  Everything else in the
`RealCharacterTable` interface is proved.
-/

namespace LargestTypicalDegrees

open scoped BigOperators Classical
open Finset CategoryTheory

/-- Every permutation is conjugate to its inverse, since inversion preserves
cycle type. -/
theorem sym_isConj_inv {n : ℕ} (x : Sym n) : IsConj x⁻¹ x := by
  exact Equiv.Perm.isConj_of_cycleType_eq (Equiv.Perm.cycleType_inv x)

/-- Characters are constant on conjugacy classes, in the `IsConj` orientation
used by the character-table constructor. -/
theorem fdRep_char_isConj {G : Type*} [Group G]
    (V : FDRep ℂ G) {x y : G} (h : IsConj x y) :
    V.character x = V.character y := by
  obtain ⟨z, rfl⟩ := isConj_iff.mp h
  exact (V.char_conj x z).symm

/-- A simple finite-dimensional representation has nonzero underlying space. -/
theorem fdRep_nontrivial_of_simple {G : Type*} [Group G]
    (V : FDRep ℂ G) [Simple V] : Nontrivial V := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hV
  apply Simple.not_isZero V
  rw [Limits.IsZero.iff_id_eq_zero]
  ext x
  exact Subsingleton.elim _ _

/-- In particular its degree is a positive natural number. -/
theorem fdRep_finrank_pos_of_simple {G : Type*} [Group G]
    (V : FDRep ℂ G) [Simple V] : 0 < Module.finrank ℂ V := by
  let _ := fdRep_nontrivial_of_simple V
  exact Module.finrank_pos

/-- Complete real-valued simple complex representations and their integral
Kronecker coefficients. -/
structure SymmetricFDRepData (n : ℕ) where
  Index : Type*
  [fintypeIndex : Fintype Index]
  rep : Index → FDRep ℂ (Sym n)
  [simple : ∀ a, CategoryTheory.Simple (rep a)]
  iso_iff : ∀ a b, Nonempty (rep a ≅ rep b) ↔ a = b
  card_eq : Nat.card Index = Nat.card (ConjClasses (Sym n))
  char_real : ∀ a x, ((rep a).character x).im = 0
  coeff : Index → Index → Index → ℕ
  coeff_eq : ∀ a b c, (coeff a b c : ℝ) =
    (Nat.card (Sym n) : ℝ)⁻¹ * ∑ x : Sym n,
      ((rep a).character x).re * ((rep b).character x).re *
        ((rep c).character x).re

namespace SymmetricFDRepData

variable {n : ℕ} (D : SymmetricFDRepData n)

local instance : Fintype D.Index := D.fintypeIndex
local instance (a : D.Index) : CategoryTheory.Simple (D.rep a) := D.simple a

/-- A real character value coerces back to the original complex value. -/
theorem ofReal_re_character (a : D.Index) (x : Sym n) :
    (((D.rep a).character x).re : ℂ) = (D.rep a).character x := by
  apply Complex.ext <;> simp [D.char_real]

/-- Inversion does not change a symmetric-group character. -/
theorem character_inv (a : D.Index) (x : Sym n) :
    (D.rep a).character x⁻¹ = (D.rep a).character x :=
  fdRep_char_isConj (D.rep a) (sym_isConj_inv x)

/-- Real first orthogonality, transported from Mathlib's complex orthogonality
for simple representations. -/
theorem row (a b : D.Index) :
    (Nat.card (Sym n) : ℝ)⁻¹ * ∑ x : Sym n,
      ((D.rep a).character x).re * ((D.rep b).character x).re =
    if a = b then 1 else 0 := by
  have h := FDRep.char_orthonormal (D.rep a) (D.rep b)
  simp_rw [D.character_inv] at h
  rw [D.iso_iff] at h
  apply Complex.ofReal_injective
  push_cast
  simp_rw [D.ofReal_re_character]
  by_cases hab : a = b
  · simp only [if_pos hab, Complex.ofReal_one]
    simpa only [if_pos hab] using h
  · simp only [if_neg hab, Complex.ofReal_zero]
    simpa only [if_neg hab] using h

/-- Package the representation data as the much smaller orthonormal-class
input. -/
noncomputable def toInput : RealCharacterTableInput (Sym n) where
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
  row := D.row
  card_eq := D.card_eq
  coeff_eq := D.coeff_eq

/-- The resulting table has product expansion, regular-character identity and
column orthogonality as proved conclusions. -/
noncomputable def toRealCharacterTable : RealCharacterTable (Sym n) :=
  D.toInput.toRealCharacterTable

end SymmetricFDRepData

end LargestTypicalDegrees
