import PlancherelMayaLaw
import BesselInfiniteVolume

/-!
# The vacuum endpoint of the Bessel determinantal law

At Bessel argument zero, the power series collapses to the Kronecker delta.
The finite Bessel kernel is consequently the diagonal projection onto the
negative sites.  Generating-determinant uniqueness and infinite-volume
projective uniqueness then identify the whole zero-argument Bessel law with
the vacuum.  Together with `PlancherelMayaLaw`, this gives a genuine
Plancherel/Maya-to-Bessel identification at the degenerate parameter `t = 0`;
it does not assert the open positive-`t` BOO theorem.
-/

noncomputable section

open scoped BigOperators Matrix ENNReal Topology Nat Classical
open Finset MeasureTheory Filter Set

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees Concentration

/-- The natural-order Bessel series at zero. -/
theorem besselJ_zero (n : ℕ) : besselJ n 0 = if n = 0 then 1 else 0 := by
  rw [besselJ]
  by_cases hn : n = 0
  · subst n
    rw [tsum_eq_single 0]
    · norm_num [besselTerm]
    · intro m hm
      have hpow : 2 * m + 0 ≠ 0 := by omega
      simp [besselTerm, hm]
  · have hterm : ∀ m : ℕ, besselTerm n 0 m = 0 := by
      intro m
      have hpow : 2 * m + n ≠ 0 := by omega
      simp [besselTerm, zero_pow hpow]
    simp_rw [hterm]
    simp [hn]

/-- The integer-order Bessel function at zero is the Kronecker delta. -/
theorem besselJZ_zero (z : ℤ) : besselJZ z 0 = if z = 0 then 1 else 0 := by
  cases z with
  | ofNat n => simp [besselJZ, besselJ_zero]
  | negSucc n => simp [besselJZ, besselJ_zero]

/-- The zero-argument BOO kernel is the vacuum projection. -/
theorem besselProjectionX_zero (p q : ℤ) :
    besselProjectionX p q 0 = if p = q ∧ p < 0 then 1 else 0 := by
  by_cases hp : p < 0
  · let a : ℕ := (-p - 1).toNat
    have hnonneg : 0 ≤ -p - 1 := by omega
    have haInt : (a : ℤ) = -p - 1 := Int.toNat_of_nonneg hnonneg
    have ha : p + ((a : ℤ) + 1) = 0 := by omega
    rw [besselProjectionX, tsum_eq_single a]
    · by_cases hqp : q = p
      · subst q
        simp only [besselTail, Nat.cast_add, Nat.cast_one, besselJZ_zero]
        rw [if_pos ha]
        simp [hp]
      · have hq0 : q + ((a : ℤ) + 1) ≠ 0 := by omega
        simp only [besselTail, Nat.cast_add, Nat.cast_one, besselJZ_zero]
        rw [if_neg hq0, if_pos ha]
        simp [Ne.symm hqp]
    · intro b hba
      have hb : p + ((b : ℤ) + 1) ≠ 0 := by
        intro hzero
        apply hba
        have habZ : (a : ℤ) = (b : ℤ) := by omega
        exact_mod_cast habZ.symm
      simp only [besselTail, Nat.cast_add, Nat.cast_one, besselJZ_zero]
      rw [if_neg hb]
      simp
  · have hterm : ∀ a : ℕ, besselTail p 0 a * besselTail q 0 a = 0 := by
      intro a
      have hp0 : p + ((a : ℤ) + 1) ≠ 0 := by
        have ha : (0 : ℤ) ≤ (a : ℤ) := by positivity
        omega
      simp only [besselTail, Nat.cast_add, Nat.cast_one, besselJZ_zero]
      rw [if_neg hp0]
      simp
    simp [besselProjectionX, hterm, hp]

/-- The negative sites in a finite coordinate window. -/
def vacuumWindow (I : Finset ℤ) : Finset I :=
  Finset.univ.filter fun i => i.1 < 0

/-- Every zero-argument finite Bessel compression is the diagonal projection
onto the negative sites. -/
theorem besselWindowKernel_zero (I : Finset ℤ) :
    besselWindowKernel I 0 = diagonalProjection (vacuumWindow I) := by
  ext i j
  rw [besselWindowKernel, besselProjectionX_zero]
  by_cases hij : i = j
  · subst j
    simp [diagonalProjection, vacuumWindow, Matrix.diagonal]
  · have hval : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    simp [diagonalProjection, vacuumWindow, Matrix.diagonal, hij, hval]

/-- The zero-argument finite Bessel law is deterministic vacuum. -/
theorem besselWindowPMF_zero (I : Finset ℤ) :
    besselWindowPMF I 0 = PMF.pure (vacuumWindow I) := by
  apply eq_of_hasProjectionGenerating
    (K := diagonalProjection (vacuumWindow I))
  · rw [← besselWindowKernel_zero I]
    exact hasProjectionGenerating_besselWindow I 0
  · exact hasProjectionGenerating_diagonalProjection (vacuumWindow I)

/-- The local coordinates of the deterministic negative-site configuration
are precisely the restricted vacuum. -/
theorem configurationToLocalBool_vacuumWindow (I : Finset ℤ) :
    configurationToLocalBool I (vacuumWindow I) = restrictBool I vacuumBool := by
  funext i
  simp [configurationToLocalBool, vacuumWindow, restrictBool, vacuumBool]

/-- All zero-argument finite-dimensional Bessel laws are restrictions of the
same vacuum point mass. -/
theorem besselFiniteDimensionalLaws_zero (I : Finset ℤ) :
    besselFiniteDimensionalLaws 0 I = Measure.dirac (restrictBool I vacuumBool) := by
  unfold besselFiniteDimensionalLaws besselLocalBooleanWindowMeasure
  change ((besselWindowPMF I 0).map (configurationToLocalBool I)).toMeasure = _
  rw [besselWindowPMF_zero, PMF.pure_map, PMF.toMeasure_pure,
    configurationToLocalBool_vacuumWindow]

/-- The vacuum point mass is a projective limit of the zero-argument Bessel
finite-dimensional laws. -/
theorem isProjectiveLimit_dirac_vacuumBool :
    IsProjectiveLimit (α := fun _ : ℤ => Bool) (Measure.dirac vacuumBool)
      (besselFiniteDimensionalLaws 0) := by
  intro I
  rw [Measure.map_dirac, besselFiniteDimensionalLaws_zero]
  rfl

/-- **Vacuum endpoint of the infinite Bessel law.** -/
theorem besselInfiniteVolumeMeasure_zero :
    (besselInfiniteVolumeMeasure 0).toMeasure = Measure.dirac vacuumBool :=
  (measure_eq_besselInfiniteVolumeMeasure_of_isProjectiveLimit 0
    isProjectiveLimit_dirac_vacuumBool).symm

/-- **Genuine endpoint Plancherel/Maya--Bessel identification.**  At zero
Poisson rate, the Poissonized Plancherel Maya law and the zero-argument Bessel
law are the same measure on the full bilateral Boolean configuration space. -/
theorem poissonizedPlancherelMaya_toMeasure_zero :
    (poissonizedPlancherelMayaPMF 0).toMeasure =
      (besselInfiniteVolumeMeasure 0).toMeasure := by
  rw [poissonizedPlancherelMayaPMF_zero, PMF.toMeasure_pure,
    besselInfiniteVolumeMeasure_zero]

/-- The vacuum itself is an ordinary Maya configuration. -/
theorem isOrdinaryMaya_vacuumBool : IsOrdinaryMaya vacuumBool := by
  rw [← mayaBool_bot]
  exact isOrdinaryMaya_mayaBool ⊥

/-- The zero-argument Bessel law is supported on the ordinary-Maya event. -/
theorem ae_isOrdinaryMaya_bessel_zero :
    ∀ᵐ η ∂(besselInfiniteVolumeMeasure 0).toMeasure, IsOrdinaryMaya η := by
  rw [besselInfiniteVolumeMeasure_zero]
  exact (MeasureTheory.ae_dirac_iff isOrdinaryMaya_countable.measurableSet).2
    isOrdinaryMaya_vacuumBool

end LargestTypicalDegrees.PlancherelMaya
