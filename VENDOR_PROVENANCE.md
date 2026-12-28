# RealRooted vendor provenance

## Sources

The 38 modules under `src/RealRooted/` are the project-local import closure of
`RealRooted.Hyperbolicity`, based on the Apache-2.0 project
<https://github.com/PerAlexandersson/RealRooted>.  The license is retained in
`REALROOTED-LICENSE.txt`.

* Base revision: `96a3b00adf22e404eefa38d78d1b606ad7edf462`
  (the last pre-4.35 main-branch revision, configured for Lean/Mathlib 4.34).
* Earlier proof-compatible revision:
  `3b69f469580d4d208e7f04f5b0c7eaaeb7806c2c`.

No upstream declaration is used as an unproved assumption.  The complete local
sources are included and independently compiled here.

## Lean 4.33.1 compatibility changes

The following eight files are exact copies from the earlier revision, whose
`if_pos`/`if_neg`, coefficient, and `Finsupp.mapDomain_apply` proof APIs match
the active 4.33.1 environment:

* `Basic/IntervalInequalities.lean`
* `Hyperbolicity.lean`
* `Mathlib/Algebra/MvPolynomial/Homogenize.lean`
* `Mathlib/Algebra/MvPolynomial/Nonnegative.lean`
* `Mathlib/Algebra/MvPolynomial/PDeriv.lean`
* `Mathlib/RingTheory/MvPolynomial/Homogeneous.lean`
* `Mathlib/RingTheory/MvPolynomial/Symmetric.lean`
* `Multiaffine.lean`

`LiebSokalOperator.lean` also uses the earlier revision, with one further
compatibility edit: its coefficient sum is written explicitly as
`(AddMonoidAlgebra.coeff F).sum`, matching 4.33.1's `MvPolynomial.sum_def`.

In the following seven files, only the real/complex import path was changed
from `Mathlib.Basic.*.Basic` to the active `Mathlib.Data.*.Basic` layout:

* `Basic/Coefficients.lean`
* `Basic/PolynomialFacts.lean`
* `Basic/ProperPosition.lean`
* `Basic/RootLists.lean`
* `Mathlib/Algebra/Polynomial/Splits.lean`
* `MultivariateStability.lean`
* `RootCountFinite.lean`

Every other vendored file is unchanged from the base revision.  The new
`StableOptionHomogenization.lean` adapter is original work in this member
directory.
