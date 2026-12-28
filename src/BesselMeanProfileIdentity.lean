/-
The actual cumulative Poissonized mean-profile identity.

The two integer laws are the squared-Bessel PMF and the accepted
arcsine-rounded law.  Their cumulative tail difference is evaluated as a
positive-part moment difference by the absolutely convergent layer-cake
theorem in `IntegerTailLaw`.
-/
import ArcsineProfileLaw
import IntegerTailLaw
import BesselSquareLaw

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees.RandomizedRounding

open LargestTypicalDegrees

/-- A bounded integer law has finite-support mass. -/
lemma finiteSupport_mass (L : BoundedLaw) : Function.HasFiniteSupport L.mass := by
  apply (lawBox L.radius).finite_toSet.subset
  intro z hz
  simp only [Function.mem_support, ne_eq] at hz
  simp only [Finset.mem_coe]
  by_contra hnot
  apply hz
  exact L.mass_eq_zero z (by simpa [lawBox] using hnot)

lemma summable_mass (L : BoundedLaw) : Summable L.mass :=
  summable_of_finite_support (finiteSupport_mass L)

lemma summable_abs_intCast_mul_mass (L : BoundedLaw) :
    Summable (fun z : ℤ => |(z : ℝ)| * L.mass z) := by
  apply summable_of_finite_support
  apply (finiteSupport_mass L).subset
  intro z hz
  simp only [Function.mem_support, ne_eq] at hz ⊢
  exact fun hmass => hz (by simp [hmass])

lemma tsum_mass (L : BoundedLaw) : (∑' z, L.mass z) = 1 := by
  calc
    (∑' z, L.mass z) = ∑ z ∈ lawBox L.radius, L.mass z := by
      apply tsum_eq_sum
      intro z hz
      exact L.mass_eq_zero z (by simpa [lawBox] using hz)
    _ = 1 := L.mass_sum

lemma integerTailMean_mass (L : BoundedLaw) (i : ℤ) :
    integerTailMean L.mass i = profile L i := by
  unfold integerTailMean profile expect
  rw [tsum_eq_sum (f := fun z : ℤ => L.mass z * tailIndicator z i)
    (s := lawBox L.radius) (fun z hz => by
      rw [L.mass_eq_zero z (by simpa [lawBox] using hz), zero_mul])]
  apply Finset.sum_congr rfl
  intro z hz
  rfl

lemma integerPositivePartMoment_mass (L : BoundedLaw) (j : ℤ) :
    integerPositivePartMoment L.mass j =
      expect L (fun z => max ((j : ℝ) - (z : ℝ)) 0) := by
  unfold integerPositivePartMoment expect
  rw [tsum_eq_sum (f := fun z : ℤ => L.mass z * max ((j : ℝ) - (z : ℝ)) 0)
    (s := lawBox L.radius) (fun z hz => by
      rw [L.mass_eq_zero z (by simpa [lawBox] using hz), zero_mul])]

end LargestTypicalDegrees.RandomizedRounding

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Real weights of the squared-Bessel integer law. -/
noncomputable def besselSquareWeight (t : ℝ) (r : ℤ) : ℝ := besselJZ r (2 * t) ^ 2

/-- Real weights of the accepted arcsine-rounded integer law. -/
noncomputable def arcsineReferenceWeight (t : ℝ) : ℤ → ℝ :=
  (arcsineRoundedLaw t).mass

lemma integerTailMean_besselSquareWeight (t : ℝ) (i : ℤ) :
    integerTailMean (besselSquareWeight t) i = besselMeanProfile t i := by
  unfold integerTailMean besselMeanProfile besselSquareWeight
  apply tsum_congr
  intro r
  by_cases hi : i < r <;> simp [tailIndicator, hi]

lemma integerTailMean_arcsineReferenceWeight (t : ℝ) (i : ℤ) :
    integerTailMean (arcsineReferenceWeight t) i = profile (arcsineRoundedLaw t) i := by
  exact integerTailMean_mass (arcsineRoundedLaw t) i

/-- **Actual cumulative mean-profile identity, positive-part form.**  The
left side is literally `∑_{i<j} (m_i - ρ_i)`. -/
theorem cumulative_besselMeanProfile_sub_arcsineProfile (t : ℝ) (j : ℤ) :
    (∑' i : ℤ, if i < j then
      besselMeanProfile t i - profile (arcsineRoundedLaw t) i else 0) =
      integerPositivePartMoment (arcsineReferenceWeight t) j -
        integerPositivePartMoment (besselSquareWeight t) j := by
  simp_rw [← integerTailMean_besselSquareWeight, ← integerTailMean_arcsineReferenceWeight]
  exact cumulativeTailMean_eq_positivePartMoment
    (besselSquareWeight t) (arcsineReferenceWeight t)
    (fun r => sq_nonneg (besselJZ r (2 * t)))
    (arcsineRoundedLaw t).mass_nonneg
    (summable_besselJZ_sq (2 * t))
    (summable_mass (arcsineRoundedLaw t))
    (summable_abs_intCast_mul_besselJZ_sq (2 * t))
    (summable_abs_intCast_mul_mass (arcsineRoundedLaw t))
    (tsum_besselJZ_sq (2 * t))
    (tsum_mass (arcsineRoundedLaw t)) j

/-- The reference positive-part moment is exactly the expectation supplied by
the accepted bounded-law API. -/
theorem integerPositivePartMoment_arcsineReferenceWeight (t : ℝ) (j : ℤ) :
    integerPositivePartMoment (arcsineReferenceWeight t) j =
      expect (arcsineRoundedLaw t) (fun z => max ((j : ℝ) - (z : ℝ)) 0) := by
  exact integerPositivePartMoment_mass (arcsineRoundedLaw t) j

end LargestTypicalDegrees
