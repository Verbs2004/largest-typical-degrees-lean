import LargestTypicalDegreesPhase5

/-!
# Compiled coverage index

The commands below make the remaining interfaces part of the checked build.
They are checks, not declarations of the missing results.

* `StandardTableauMainInputs` exposes the all-shape degree identification,
  global maximum estimate, Hardy--Ramanujan input, and entropy tail used by
  the conditional Section 6 assembly.
* `CornerBranchingSystem` is only a linear dimension interface.  No general
  equivariant Specht action or irreducibility theorem is claimed.
* `tendsto_hookCount_div_of_central_empirical` still takes the central weak
  translated-hookEvent limit as a hypothesis.  The exterior estimate is proved.
* `orthogonalProjectionPMF` covers finite real orthogonal projections only.
  It does not construct the actual Poissonized Plancherel Maya/BOO law, handle
  contractive finite Bessel windows, or pass to infinite volume.
* `StandardTableauEntropyTail` remains an explicit analytic input.  The finite
  projection package does not supply nonlinear strong-Rayleigh concentration,
  de-Poissonization, or the cubic entropy tail.
-/

open LargestTypicalDegrees
open LargestTypicalDegrees.Concentration

#check LargestTypicalDegrees.StandardTableauMainInputs
#check LargestTypicalDegrees.kronecker_asymptotic_of_standardTableauMainInputs
#check LargestTypicalDegrees.StandardTableauEntropyTail
#check LargestTypicalDegrees.CornerBranchingSystem
#check LargestTypicalDegrees.CornerBranchingSystem.finrank_space_eq_standardTableauCount
#check LargestTypicalDegrees.extremeSymmetricCompleteFDRepData_trivial_spec
#check LargestTypicalDegrees.extremeSymmetricCompleteFDRepData_sign_spec
#check LargestTypicalDegrees.tendsto_hookCount_div_of_central_empirical
#check LargestTypicalDegrees.Concentration.HasProjectionGenerating
#check LargestTypicalDegrees.Concentration.orthogonalProjectionPMF
#check LargestTypicalDegrees.Concentration.hasProjectionGenerating_orthogonalProjection
#check LargestTypicalDegrees.Concentration.pmfMeasureReal_mixed_orthogonalProjection
#check LargestTypicalDegrees.standardTableauDegree_eq_partitionStandardTableauCount
#check LargestTypicalDegrees.extremeSymmetricCompletePartitionTable_degree_eq_adjusted
