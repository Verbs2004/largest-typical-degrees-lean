# Lean 4 formalization: The largest and typical degrees of the symmetric group

Unconditional Lean 4 (4.33.1) formalization of the three main theorems of V. Nwabuisi, *The largest and typical degrees of the symmetric group*, Hexagon preprint `hexagon:2612.10545` (https://hexagonmath.org/2612.10545).

## Main formalized theorems

The public entry point is `src/PaperMainTheorems.lean`:

- **`LargestTypicalDegrees.paper_maximal_degrees_and_sturmian`** (Theorem 1): proves the global maximal-degree asymptotic at $\mathfrak{d}$, full weak Sturmian crystallization of near-maximizers, fixed-lag hook-length limits, the $4/\pi$ removable-corner limit, and the explicit single-threshold rounded partition with unit interval discrepancy and $O(n^{1/4})$ error.
- **`LargestTypicalDegrees.Concentration.paper_almost_sure_plancherel_entropy`** (Theorem 2): proves almost-sure convergence of the Plancherel information to $H$ (`sineEntropyConstant`) under any coupling across ranks.
- **`LargestTypicalDegrees.Concentration.paper_kronecker_asymptotic`** (Theorem 3): proves the maximal Kronecker bounds and the typical Kronecker asymptotic, eventual positivity, and $O(n^{-1})$ total-variation distance for arbitrarily coupled Plancherel triples.

## Verification status

- **638 Lean source modules** in `src/`, compiled cleanly from empty `.olean`s (`build-clean.log`).
- **834 targeted axiom audits** in `AuditNext.lean` (`audit-clean-check.log`): every audited declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- No `sorry`, `admit`, custom axioms, `unsafe`, or `opaque` declarations occur anywhere in the source tree.
- Source SHA-256 manifest recorded and checked in `SOURCES.sha256` (`hash-clean-check.log`).
- `src/RealRooted/` vendors the local import closure of Per Alexandersson's Apache-2.0 `RealRooted` library adapted for Lean 4.33.1; see `VENDOR_PROVENANCE.md` and `REALROOTED-LICENSE.txt` (additional third-party notices in `THIRD_PARTY_LICENSE.txt`).
- `LargestTypicalDegrees.lean` retains the standalone initial algebraic and Sturmian core.

## Building and auditing

Requires Lean 4.33.1 with Mathlib on `LEAN_PATH`:

```bash
./build-clean.sh
```

This compiles all 638 modules from scratch in topological order (`all_modules.txt`), runs `lean AuditNext.lean`, checks all 834 axiom outputs via `python3 check_audit.py`, and verifies `SOURCES.sha256`.
