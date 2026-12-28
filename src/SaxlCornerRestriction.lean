import SaxlPieriRestriction
import YoungCorners

/-!
# Nonzero Pieri maps for corner deletion

Deleting a corner is a horizontal strip.  The general horizontal-strip Pieri
construction therefore gives a nonzero linear map between the corresponding
Specht modules with the explicit Young-subgroup equivariance property.  This is
not yet the full direct-sum corner-branching equivalence.
-/

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

/-- A corner-deleted diagram forms a horizontal strip in the original diagram. -/
theorem horizontalStrip_removeCorner {μ : YoungDiagram} {r : ℕ}
    (hr : cornerRow μ r) : OAI.Saxl.HorizontalStrip (removeCorner μ hr) μ := by
  constructor
  · intro x hx
    exact ((mem_removeCorner hr).mp hx).2
  · intro x hxμ hxν y hyμ hyν hcol
    have hx : x = (r, μ.rowLen r - 1) := by
      by_contra hne
      exact hxν ((mem_removeCorner hr).mpr ⟨hne, hxμ⟩)
    have hy : y = (r, μ.rowLen r - 1) := by
      by_contra hne
      exact hyν ((mem_removeCorner hr).mpr ⟨hne, hyμ⟩)
    exact hx.trans hy.symm

/-- Every corner deletion has a nonzero Pieri map with the explicit
Young-subgroup equivariance law. -/
theorem nonzero_cornerPieri {a n : ℕ} {μ : YoungDiagram} {r : ℕ}
    (hr : cornerRow μ r) (s : OAI.Saxl.Tableau a (removeCorner μ hr))
    (t : OAI.Saxl.Tableau n μ) :
    ∃ F : OAI.Saxl.Specht t →ₗ[ℂ] OAI.Saxl.Specht s, F ≠ 0 ∧
      ∀ (g : Equiv.Perm (Fin n)) (h : Equiv.Perm (Fin a)),
        (∀ k, g (OAI.Saxl.tableauInclusion s t (horizontalStrip_removeCorner hr).1 k) =
          OAI.Saxl.tableauInclusion s t (horizontalStrip_removeCorner hr).1 (h k)) →
        ∀ x, F (OAI.Saxl.spechtRep t g x) = OAI.Saxl.spechtRep s h (F x) := by
  exact OAI.Saxl.pieri_strip_restriction s t (horizontalStrip_removeCorner hr)

end

end LargestTypicalDegrees
