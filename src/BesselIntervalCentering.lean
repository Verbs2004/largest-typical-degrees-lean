/-
Exact projection/mean-profile centering for Bessel interval deviations.

The diagonal BOO projection is the tail mean of the squared-Bessel integer
law.  The accepted uniform cumulative mean-profile comparison consequently
bounds every finite-interval projection/arcsine discrepancy by twice the
cumulative constant.
-/
import BesselAllIntervalGood
import BesselProfileFourier

noncomputable section

open scoped BigOperators Topology NNReal ENNReal Classical
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.RandomizedRounding

/-- The natural numbers parametrize the integers strictly above `i`. -/
def natEquivIntIoi (i : ℤ) : ℕ ≃ Set.Ioi i where
  toFun a := ⟨i + ((a + 1 : ℕ) : ℤ), by simp only [Set.mem_Ioi]; omega⟩
  invFun r := (r.1 - i - 1).toNat
  left_inv a := by
    have heq : (((i + ((a + 1 : ℕ) : ℤ) - i - 1).toNat : ℕ) : ℤ) = (a : ℤ) := by
      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤
        i + ((a + 1 : ℕ) : ℤ) - i - 1)]
      push_cast
      ring
    exact_mod_cast heq
  right_inv r := by
    apply Subtype.ext
    dsimp
    have hr := r.2
    change i < r.1 at hr
    rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ r.1 - i - 1)]
    push_cast
    ring

/-- **The BOO diagonal is exactly the squared-Bessel tail mean.** -/
theorem besselProjectionX_diag_eq_besselMeanProfile (t : ℝ) (i : ℤ) :
    besselProjectionX i i (2 * t) = besselMeanProfile t i := by
  let e := natEquivIntIoi i
  have h := e.tsum_eq (fun r : Set.Ioi i => besselJZ (r : ℤ) (2 * t) ^ 2)
  have h' : (∑' a : ℕ, besselJZ (i + ((a + 1 : ℕ) : ℤ)) (2 * t) ^ 2) =
      ∑' r : Set.Ioi i, besselJZ (r : ℤ) (2 * t) ^ 2 := by
    simpa [e, natEquivIntIoi] using h
  unfold besselProjectionX besselTail besselMeanProfile
  calc
    (∑' a : ℕ, besselJZ (i + ((a + 1 : ℕ) : ℤ)) (2 * t) *
        besselJZ (i + ((a + 1 : ℕ) : ℤ)) (2 * t)) =
        ∑' a : ℕ, besselJZ (i + ((a + 1 : ℕ) : ℤ)) (2 * t) ^ 2 := by
      apply tsum_congr
      intro a
      ring
    _ = ∑' r : Set.Ioi i, besselJZ (r : ℤ) (2 * t) ^ 2 := h'
    _ = ∑' r : ℤ, (Set.Ioi i).indicator
        (fun z => besselJZ z (2 * t) ^ 2) r := by
      simpa only [] using _root_.tsum_subtype (Set.Ioi i)
        (fun z : ℤ => besselJZ z (2 * t) ^ 2)
    _ = ∑' r : ℤ, if i < r then besselJZ r (2 * t) ^ 2 else 0 := by
      apply tsum_congr
      intro r
      by_cases hr : i < r <;> simp [Set.indicator, hr]

/-- Absolute convergence of each cumulative mean-profile difference. -/
theorem summable_cumulative_besselMeanProfile_sub_arcsineProfile (t : ℝ) (j : ℤ) :
    Summable (fun i : ℤ => if i < j then
      besselMeanProfile t i - profile (arcsineRoundedLaw t) i else 0) := by
  let p : ℤ → ℝ := besselSquareWeight t
  let q : ℤ → ℝ := arcsineReferenceWeight t
  have hp0 : ∀ x, 0 ≤ p x := fun x => sq_nonneg (besselJZ x (2 * t))
  have hq0 : ∀ x, 0 ≤ q x := (arcsineRoundedLaw t).mass_nonneg
  have hp : Summable p := summable_besselJZ_sq (2 * t)
  have hq : Summable q := summable_mass (arcsineRoundedLaw t)
  have hpabs : Summable (fun x : ℤ => |(x : ℝ)| * p x) :=
    summable_abs_intCast_mul_besselJZ_sq (2 * t)
  have hqabs : Summable (fun x : ℤ => |(x : ℝ)| * q x) :=
    summable_abs_intCast_mul_mass (arcsineRoundedLaw t)
  have hpsum : (∑' x, p x) = 1 := tsum_besselJZ_sq (2 * t)
  have hqsum : (∑' x, q x) = 1 := tsum_mass (arcsineRoundedLaw t)
  let F : (ℤ × ℤ) × ℤ → ℝ := fun w => p w.1.1 * q w.1.2 *
    (if w.2 < j then tailDifference w.1.1 w.1.2 w.2 else 0)
  have hF : Summable F :=
    summable_pair_truncated_tailDifference p q hp0 hq0 hp hq hpabs hqabs j
  have hswap : Summable (fun w : ℤ × (ℤ × ℤ) => F w.swap) := hF.prod_symm
  have hsum := hswap.prod
  apply hsum.congr
  intro i
  change (∑' z : ℤ × ℤ, p z.1 * q z.2 *
    (if i < j then tailDifference z.1 z.2 i else 0)) = _
  rw [tsum_pair_tailDifference p q hp0 hq0 hp hq hpsum hqsum i j]
  change (if i < j then integerTailMean (besselSquareWeight t) i -
    integerTailMean (arcsineReferenceWeight t) i else 0) = _
  rw [integerTailMean_besselSquareWeight, integerTailMean_arcsineReferenceWeight]

/-- Split a cumulative sum at a finite integer interval. -/
theorem tsum_ite_lt_add_sum_Ico {f : ℤ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (ha : Summable (fun i => if i < a then f i else 0))
    (hb : Summable (fun i => if i < b then f i else 0)) :
    (∑' i, if i < b then f i else 0) =
      (∑' i, if i < a then f i else 0) + ∑ i ∈ Finset.Ico a b, f i := by
  let g : ℤ → ℝ := fun i => if i ∈ Finset.Ico a b then f i else 0
  have hg : Summable g := by
    apply summable_of_finite_support
    apply (Finset.Ico a b).finite_toSet.subset
    intro i hi
    simp only [Function.mem_support, ne_eq] at hi
    by_contra himem
    have hi' : i ∉ Finset.Ico a b := himem
    apply hi
    change (if i ∈ Finset.Ico a b then f i else 0) = 0
    exact if_neg hi'
  have hpoint : (fun i => if i < b then f i else 0) =
      (fun i => (if i < a then f i else 0) + g i) := by
    funext i
    simp only [g, Finset.mem_Ico]
    by_cases hia : i < a <;> by_cases hib : i < b <;>
      simp [hia, hib] <;> omega
  rw [hpoint, ha.tsum_add hg]
  congr 1
  calc
    (∑' i, g i) = ∑ i ∈ Finset.Ico a b, g i := by
      apply tsum_eq_sum (f := g) (s := Finset.Ico a b)
      intro i hi
      change (if i ∈ Finset.Ico a b then f i else 0) = 0
      exact if_neg hi
    _ = ∑ i ∈ Finset.Ico a b, f i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact if_pos hi

/-- **Every finite interval's mean-profile discrepancy is a difference of the
accepted cumulative discrepancies.** -/
theorem sum_besselMeanProfile_sub_arcsineProfile_Ico (t : ℝ) (a b : ℤ)
    (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b,
      (besselMeanProfile t i - profile (arcsineRoundedLaw t) i)) =
      (∑' i : ℤ, if i < b then
        besselMeanProfile t i - profile (arcsineRoundedLaw t) i else 0) -
      (∑' i : ℤ, if i < a then
        besselMeanProfile t i - profile (arcsineRoundedLaw t) i else 0) := by
  have h := tsum_ite_lt_add_sum_Ico
    (f := fun i => besselMeanProfile t i - profile (arcsineRoundedLaw t) i)
    hab (summable_cumulative_besselMeanProfile_sub_arcsineProfile t a)
      (summable_cumulative_besselMeanProfile_sub_arcsineProfile t b)
  linarith

/-- Uniform additive projection-versus-arcsine centering error on an interval. -/
theorem abs_sum_besselProjectionX_sub_smoothedArcsine_Ico_le
    {t : ℝ} (ht : 1 ≤ t) (a : ℤ) (h : ℕ) :
    |∑ i ∈ Finset.Ico a (a + (h : ℤ)),
      (besselProjectionX i i (2 * t) - smoothedArcsine t i)| ≤
      2 * ((152 / 3 : ℝ) / Real.pi) := by
  have hrho : profile (arcsineRoundedLaw t) = smoothedArcsine t := by
    funext i
    exact profile_arcsineRoundedLaw (by linarith) i
  simp_rw [besselProjectionX_diag_eq_besselMeanProfile, ← hrho]
  rw [sum_besselMeanProfile_sub_arcsineProfile_Ico t a (a + (h : ℤ)) (by omega)]
  have ha := abs_cumulative_besselMeanProfile_sub_arcsineProfile_le ht a
  have hb := abs_cumulative_besselMeanProfile_sub_arcsineProfile_le ht (a + (h : ℤ))
  calc
    |(∑' i : ℤ, if i < a + (h : ℤ) then
        besselMeanProfile t i - profile (arcsineRoundedLaw t) i else 0) -
      (∑' i : ℤ, if i < a then
        besselMeanProfile t i - profile (arcsineRoundedLaw t) i else 0)| ≤
      |(∑' i : ℤ, if i < a + (h : ℤ) then
        besselMeanProfile t i - profile (arcsineRoundedLaw t) i else 0)| +
      |(∑' i : ℤ, if i < a then
        besselMeanProfile t i - profile (arcsineRoundedLaw t) i else 0)| :=
      abs_sub _ _
    _ ≤ (152 / 3 : ℝ) / Real.pi + (152 / 3 : ℝ) / Real.pi :=
      add_le_add hb ha
    _ = 2 * ((152 / 3 : ℝ) / Real.pi) := by ring

end LargestTypicalDegrees.Concentration
