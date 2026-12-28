import SpechtExtremeNonisomorphism
import SaxlCornerRestriction
import SaxlDegreeBounds
import SpechtCornerBranching

/-!
# Specht development: standard bases, dimensions, and linear branching

This root exports standard-polytabloid independence, full spanning in the
ordinary complex Specht submodule, genuine standard-polytabloid bases in both
models, the standard-tableau dimension formula, and the actual linear
`CornerBranchingSystem`.  It also exports the equivalence between word-space
and slice-tabloid Specht models.

The dimension proof uses forward/backward corner branching and the completed
irreducible-character classification as an alternative to Garnir
straightening.  The branching system is linear; no direct-sum restriction
equivalence of representations is asserted.
-/
