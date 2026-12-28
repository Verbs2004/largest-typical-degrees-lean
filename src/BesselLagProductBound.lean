/-
Direct product-series bounds used for the Bessel lag correlations.
-/
import BesselSquareLaw

open scoped BigOperators Topology

namespace LargestTypicalDegrees

/-- A nonnegative diagonal product is dominated by the full product series. -/
lemma summable_mul_of_summable_nonneg' {ι : Type*} {f g : ι → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i) :
    Summable (fun i => f i * g i) := by
  have hprod : Summable (fun z : ι × ι => f z.1 * g z.2) :=
    hf.mul_of_nonneg hg hf0 hg0
  have hinj : Function.Injective (fun i : ι => (i, i)) := by
    intro i j hij
    exact congrArg Prod.fst hij
  exact hprod.comp_injective hinj

/-- The sum of a nonnegative diagonal product is at most the product of the sums. -/
lemma tsum_mul_le_tsum_mul_tsum {ι : Type*} {f g : ι → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i) :
    (∑' i, f i * g i) ≤ (∑' i, f i) * (∑' i, g i) := by
  have hprod : Summable (fun z : ι × ι => f z.1 * g z.2) :=
    hf.mul_of_nonneg hg hf0 hg0
  have hinj : Function.Injective (fun i : ι => (i, i)) := by
    intro i j hij
    exact congrArg Prod.fst hij
  calc
    (∑' i, f i * g i) ≤ ∑' z : ι × ι, f z.1 * g z.2 := by
      exact tsum_comp_le_tsum_of_inj hprod
        (fun z => mul_nonneg (hf0 z.1) (hg0 z.2)) hinj
    _ = (∑' i, f i) * (∑' i, g i) := (hf.tsum_mul_tsum hg hprod).symm

/-- Every shifted product of squared Bessel coefficients is summable. -/
lemma summable_besselJZ_sq_mul_sq_shift (a b : ℤ) (x : ℝ) :
    Summable (fun i : ℤ => besselJZ (i + a) x ^ 2 * besselJZ (i + b) x ^ 2) := by
  have ha : Summable (fun i : ℤ => besselJZ (i + a) x ^ 2) := by
    simpa only [Function.comp_def, Equiv.coe_addRight] using
      ((Equiv.addRight a).summable_iff).2 (summable_besselJZ_sq x)
  have hb : Summable (fun i : ℤ => besselJZ (i + b) x ^ 2) := by
    simpa only [Function.comp_def, Equiv.coe_addRight] using
      ((Equiv.addRight b).summable_iff).2 (summable_besselJZ_sq x)
  exact summable_mul_of_summable_nonneg' ha hb
    (fun i => sq_nonneg _) (fun i => sq_nonneg _)

/-- The normalized Bessel-square Gram identity bounds every shifted square product by one. -/
lemma tsum_besselJZ_sq_mul_sq_shift_le_one (a b : ℤ) (x : ℝ) :
    (∑' i : ℤ, besselJZ (i + a) x ^ 2 * besselJZ (i + b) x ^ 2) ≤ 1 := by
  have ha : Summable (fun i : ℤ => besselJZ (i + a) x ^ 2) := by
    simpa only [Function.comp_def, Equiv.coe_addRight] using
      ((Equiv.addRight a).summable_iff).2 (summable_besselJZ_sq x)
  have hb : Summable (fun i : ℤ => besselJZ (i + b) x ^ 2) := by
    simpa only [Function.comp_def, Equiv.coe_addRight] using
      ((Equiv.addRight b).summable_iff).2 (summable_besselJZ_sq x)
  calc
    (∑' i : ℤ, besselJZ (i + a) x ^ 2 * besselJZ (i + b) x ^ 2) ≤
        (∑' i : ℤ, besselJZ (i + a) x ^ 2) *
          (∑' i : ℤ, besselJZ (i + b) x ^ 2) :=
      tsum_mul_le_tsum_mul_tsum ha hb
        (fun i => sq_nonneg _) (fun i => sq_nonneg _)
    _ = 1 := by
      have hA : (∑' i : ℤ, besselJZ (i + a) x ^ 2) = 1 := by
        calc
          (∑' i : ℤ, besselJZ (i + a) x ^ 2) = ∑' i : ℤ, besselJZ i x ^ 2 := by
            simpa only [Equiv.coe_addRight] using
              (Equiv.addRight a).tsum_eq (fun i : ℤ => besselJZ i x ^ 2)
          _ = 1 := tsum_besselJZ_sq x
      have hB : (∑' i : ℤ, besselJZ (i + b) x ^ 2) = 1 := by
        calc
          (∑' i : ℤ, besselJZ (i + b) x ^ 2) = ∑' i : ℤ, besselJZ i x ^ 2 := by
            simpa only [Equiv.coe_addRight] using
              (Equiv.addRight b).tsum_eq (fun i : ℤ => besselJZ i x ^ 2)
          _ = 1 := tsum_besselJZ_sq x
      rw [hA, hB, mul_one]

end LargestTypicalDegrees
