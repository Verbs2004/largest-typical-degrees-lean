import CanonicalSaxlLabels

/-!
# Canonical Wedderburn/Specht Kronecker comparison

The invariant-space coefficients of a complete `FDRep` character table agree,
under the canonical labels, with the genuine intertwining-space Kronecker
coefficients of the accepted word-space Specht model.
-/

noncomputable section

open CategoryTheory
open scoped BigOperators Classical TensorProduct

namespace LargestTypicalDegrees

/-- Symmetric-group characters are invariant under inversion, by ambivalence. -/
theorem acceptedSaxl_character_inv {n : ℕ} (P : Nat.Partition n) (x : Sym n) :
    (OAI.Saxl.spechtRep (acceptedSaxlTableau P)).character x⁻¹ =
      (OAI.Saxl.spechtRep (acceptedSaxlTableau P)).character x :=
  fdRep_char_isConj (acceptedSaxlFDRep P) (sym_isConj_inv x)

/-- Character-average formula for the actual accepted word-space Kronecker
coefficient.  The coefficient is a natural number cast to `ℂ`. -/
theorem acceptedSaxl_kronecker_cast_character_average {n : ℕ}
    (P Q R : Nat.Partition n) :
    (OAI.Saxl.kronecker (acceptedSaxlTableau P) (acceptedSaxlTableau Q)
      (acceptedSaxlTableau R) : ℂ) =
      (Nat.card (Sym n) : ℂ)⁻¹ * ∑ x : Sym n,
        (OAI.Saxl.spechtRep (acceptedSaxlTableau P)).character x *
        (OAI.Saxl.spechtRep (acceptedSaxlTableau Q)).character x *
        (OAI.Saxl.spechtRep (acceptedSaxlTableau R)).character x := by
  letI : Invertible (Nat.card (Sym n) : ℂ) :=
    invertibleOfNonzero (OAI.Saxl.complex_card_ne_zero _)
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    (V := OAI.Saxl.Specht (acceptedSaxlTableau R))
    (W := OAI.Saxl.Specht (acceptedSaxlTableau P) ⊗[ℂ]
      OAI.Saxl.Specht (acceptedSaxlTableau Q))
    (OAI.Saxl.spechtRep (acceptedSaxlTableau R))
    ((OAI.Saxl.spechtRep (acceptedSaxlTableau P)).tprod
      (OAI.Saxl.spechtRep (acceptedSaxlTableau Q)))
  change (Nat.card (Sym n) : ℂ)⁻¹ * ∑ x : Sym n,
      ((OAI.Saxl.spechtRep (acceptedSaxlTableau P)).tprod
        (OAI.Saxl.spechtRep (acceptedSaxlTableau Q))).character x *
      (OAI.Saxl.spechtRep (acceptedSaxlTableau R)).character x⁻¹ =
    (OAI.Saxl.kronecker (acceptedSaxlTableau P) (acceptedSaxlTableau Q)
      (acceptedSaxlTableau R) : ℂ) at h
  rw [← h]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp only [Representation.char_tensor, Pi.mul_apply, acceptedSaxl_character_inv]

namespace CompleteFDRepData

variable {n : ℕ} (D : CompleteFDRepData (Sym n))

local instance : Fintype D.Index := D.fintypeIndex
local instance (a : D.Index) : CategoryTheory.Simple (D.rep a) := D.simple a

/-- Complex character-average formula for a complete family's invariant-space
Kronecker coefficient. -/
theorem coeff_cast_character_average (a b c : D.Index) :
    (D.coeff a b c : ℂ) =
      (Nat.card (Sym n) : ℂ)⁻¹ * ∑ x : Sym n,
        (D.rep a).character x * (D.rep b).character x * (D.rep c).character x := by
  have h := D.coeff_eq (ambivalent_sym n) a b c
  apply_fun (fun r : ℝ => (r : ℂ)) at h
  push_cast at h
  simp_rw [D.ofReal_re_character (ambivalent_sym n)] at h
  exact h

/-- Under the canonical labels, the complete-family coefficient is exactly the
actual word-space Specht intertwining-space Kronecker coefficient. -/
theorem coeff_eq_acceptedSaxl_kronecker (a b c : D.Index) :
    D.coeff a b c =
      OAI.Saxl.kronecker
        (acceptedSaxlTableau (D.canonicalPartition a))
        (acceptedSaxlTableau (D.canonicalPartition b))
        (acceptedSaxlTableau (D.canonicalPartition c)) := by
  apply Nat.cast_injective (R := ℂ)
  rw [D.coeff_cast_character_average, acceptedSaxl_kronecker_cast_character_average]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [D.character_eq_acceptedSaxl a, D.character_eq_acceptedSaxl b,
    D.character_eq_acceptedSaxl c]

/-- The constructed real character table has the same canonical Specht
Kronecker coefficients. -/
theorem toRealCharacterTable_coeff_eq_acceptedSaxl_kronecker (a b c : D.Index) :
    (D.toRealCharacterTable (ambivalent_sym n)).coeff a b c =
      OAI.Saxl.kronecker
        (acceptedSaxlTableau (D.canonicalPartition a))
        (acceptedSaxlTableau (D.canonicalPartition b))
        (acceptedSaxlTableau (D.canonicalPartition c)) :=
  D.coeff_eq_acceptedSaxl_kronecker a b c

end CompleteFDRepData

/-- The actual arbitrary-index Wedderburn character table computes the genuine
accepted word-space Kronecker coefficients at the canonical labels. -/
theorem symmetricRealCharacterTable_coeff_eq_acceptedSaxl_kronecker {n : ℕ}
    (a b c : (symmetricRealCharacterTable n).Index) :
    (symmetricRealCharacterTable n).coeff a b c =
      OAI.Saxl.kronecker
        (acceptedSaxlTableau (wedderburnCanonicalPartition a))
        (acceptedSaxlTableau (wedderburnCanonicalPartition b))
        (acceptedSaxlTableau (wedderburnCanonicalPartition c)) :=
  (completeFDRepData (Sym n)).coeff_eq_acceptedSaxl_kronecker a b c

end LargestTypicalDegrees
