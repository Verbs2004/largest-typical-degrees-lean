/-
The two entry formulas for the Bessel projection/phase commutator.
-/
import BesselLagFourierCore

open scoped BigOperators Topology Nat Real Complex lp ENNReal
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- The commutator `[P_t,M_u]`. -/
noncomputable def besselCommutator (t u : ℝ) : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  besselProjectionOperator t * lpPhase u - lpPhase u * besselProjectionOperator t

/-- The same commutator in the basis conjugated by `U_{-t}`. -/
noncomputable def besselConjugatedCommutator (t u : ℝ) : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  lpNeg * besselPhaseOperator t u - besselPhaseOperator t u * lpNeg

lemma besselProjectionOperator_coord (t : ℝ) (i j : ℤ) :
    besselProjectionOperator t (lpCoord j) i = (besselProjection i j t : ℂ) := by
  rw [besselProjectionOperator_apply]
  rw [tsum_eq_single j]
  · simp
  · intro k hk
    simp [lpCoord_apply, hk]

lemma besselPhaseOperator_coord (t u : ℝ) (i j : ℤ) :
    besselPhaseOperator t u (lpCoord j) i = besselConjugateKernel t u i j := by
  rw [besselPhaseOperator_apply]
  rw [tsum_eq_single j]
  · simp
  · intro k hk
    simp [lpCoord_apply, hk]

/-- Original-basis commutator entries. -/
theorem besselCommutator_coord (t u : ℝ) (i j : ℤ) :
    besselCommutator t u (lpCoord j) i =
      (besselProjection i j t : ℂ) *
        (Complex.exp ((j : ℂ) * (u : ℂ) * Complex.I) -
          Complex.exp ((i : ℂ) * (u : ℂ) * Complex.I)) := by
  unfold besselCommutator
  change besselProjectionOperator t (lpPhase u (lpCoord j)) i -
    lpPhase u (besselProjectionOperator t (lpCoord j)) i = _
  rw [besselProjectionOperator_apply]
  have hsecond : lpPhase u (besselProjectionOperator t (lpCoord j)) i =
      Complex.exp ((i : ℂ) * (u : ℂ) * Complex.I) * (besselProjection i j t : ℂ) := by
    change Complex.exp ((i : ℂ) * (u : ℂ) * Complex.I) *
      besselProjectionOperator t (lpCoord j) i = _
    rw [besselProjectionOperator_coord]
  rw [hsecond]
  simp only [lpPhase_apply]
  rw [tsum_eq_single j]
  · simp
    ring
  · intro k hk
    simp [lpCoord_apply, hk]

/-- Negative-site quadrant entries after conjugation. -/
theorem besselConjugatedCommutator_coord (t u : ℝ) (i j : ℤ) :
    besselConjugatedCommutator t u (lpCoord j) i =
      ((if i < 0 then (1 : ℂ) else 0) - (if j < 0 then (1 : ℂ) else 0)) *
        besselConjugateKernel t u i j := by
  have hneg (j : ℤ) : lpNeg (lpCoord j) = if j < 0 then lpCoord j else 0 := by
    by_cases hj : j < 0
    · apply lp.ext
      funext i
      simp [hj, lpCoord_apply] <;> omega
    · apply lp.ext
      funext i
      simp [hj, lpCoord_apply] <;> omega
  unfold besselConjugatedCommutator
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
    lpNeg_apply, besselPhaseOperator_coord, hneg]
  by_cases hi : i < 0 <;> by_cases hj : j < 0 <;>
    simp [hi, hj, besselPhaseOperator_coord]

/-- The two commutators are unitarily conjugate by the Bessel shifts. -/
theorem besselConjugatedCommutator_eq (t u : ℝ) (f : ℓ²(ℤ, ℂ)) :
    besselConjugatedCommutator t u f =
      besselShiftIsometry (-2 * t)
        (besselCommutator t u (besselShiftIsometry (2 * t) f)) := by
  let S : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) := besselShiftOperator (2 * t)
  let T : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) := besselShiftOperator (-2 * t)
  have hTS : T * S = 1 := by
    dsimp [T, S]
    rw [show -2 * t = -(2 * t) by ring]
    exact besselShiftOperator_neg_mul (2 * t)
  let N : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) := T * lpPhase u * S
  have hmul : T * besselCommutator t u * S = besselConjugatedCommutator t u := by
    unfold besselCommutator besselConjugatedCommutator
      besselProjectionOperator besselPhaseOperator
    change T * (S * lpNeg * T * lpPhase u - lpPhase u * (S * lpNeg * T)) * S =
      lpNeg * N - N * lpNeg
    calc
      _ = (T * S) * lpNeg * N - N * lpNeg * (T * S) := by
        dsimp [N]
        noncomm_ring
      _ = _ := by rw [hTS]; simp
  simp only [besselShiftIsometry_apply]
  change besselConjugatedCommutator t u f = T (besselCommutator t u (S f))
  rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, hmul]

end LargestTypicalDegrees
