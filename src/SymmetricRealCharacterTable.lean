import WedderburnRepresentations

/-!
# The real character table of every symmetric group

This is the actual arbitrary-rank instantiation requested by the Kronecker
formalization.  The characters come from the standard simple representations
of the Wedderburn blocks of `ℂ[Symm n]`.  They are real by ambivalence.
-/

noncomputable section

open scoped BigOperators Classical

namespace LargestTypicalDegrees

/-- The real character table of `Sym n`, for every rank. -/
noncomputable def symmetricRealCharacterTable (n : ℕ) : RealCharacterTable (Sym n) :=
  symmetricTableOfCompleteFDRepData (completeFDRepData (Sym n))

local instance instFintypeSymmetricRealCharacterTable (n : ℕ) :
    Fintype (symmetricRealCharacterTable n).Index :=
  (symmetricRealCharacterTable n).fintypeIndex

/-- Product expansion in the actual symmetric character table. -/
theorem symmetricRealCharacterTable_product (n : ℕ)
    (a b : (symmetricRealCharacterTable n).Index) (x : Sym n) :
    (symmetricRealCharacterTable n).char a x * (symmetricRealCharacterTable n).char b x =
      ∑ c, ((symmetricRealCharacterTable n).coeff a b c : ℝ) *
        (symmetricRealCharacterTable n).char c x := by
  exact (symmetricRealCharacterTable n).product_expansion a b x

/-- The regular-character identity in the actual symmetric character table. -/
theorem symmetricRealCharacterTable_regular (n : ℕ) (x : Sym n) :
    ∑ a : (symmetricRealCharacterTable n).Index,
      ((symmetricRealCharacterTable n).degree a : ℝ) *
        (symmetricRealCharacterTable n).char a x =
      @ite ℝ (x = 1) (Classical.propDecidable (x = 1))
        (Nat.card (Sym n) : ℝ) 0 := by
  exact (symmetricRealCharacterTable n).regular x

/- Column orthogonality is available directly as `(symmetricRealCharacterTable n).column x y`. -/

end LargestTypicalDegrees
