/-
The independent pair of squared-Bessel integer laws.

This file proves integrability from the actual PMF masses, the exact second
moment of the difference, and its real and complex characteristic functions.
No determinantal or positive-time Plancherel/BOO identification is assumed.
-/
import BesselAllMoments

open scoped BigOperators Topology Nat Real Complex ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees

/-- A PMF measure is the sum of its weighted Dirac masses. -/
lemma pmf_toMeasure_eq_sum_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (p : PMF α) :
    p.toMeasure = Measure.sum (fun x => p x • Measure.dirac x) := by
  ext s hs
  rw [PMF.toMeasure_apply p hs, Measure.sum_apply _ hs]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ s <;> simp [Measure.smul_apply, hx]

lemma integrable_of_summable_pmf_norm {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : PMF α) (f : α → E)
    (hf : Summable (fun x => (p x).toReal * ‖f x‖)) : Integrable f p.toMeasure := by
  rw [pmf_toMeasure_eq_sum_dirac]
  exact integrable_sum_dirac (fun x => PMF.apply_ne_top p x) hf

lemma integrable_intCast_pow_besselSquarePMF (m : ℕ) (t : ℝ) :
    Integrable (fun z : ℤ => (z : ℝ) ^ m) (besselSquarePMF t).toMeasure := by
  apply integrable_of_summable_pmf_norm
  simp only [besselSquarePMF_apply_toReal, norm_pow, Real.norm_eq_abs]
  have h := (summable_intCast_pow_mul_besselJZ_sq m (2 * t)).norm
  apply h.congr
  intro z
  simp only [norm_mul, norm_pow, Real.norm_eq_abs, sq_abs,
    abs_of_nonneg (sq_nonneg (besselJZ z (2 * t))), mul_comm]

/-- The product measure of two independent copies of the squared-Bessel law. -/
noncomputable def besselPairMeasure (t : ℝ) : Measure (ℤ × ℤ) :=
  (besselSquarePMF t).toMeasure.prod (besselSquarePMF t).toMeasure

instance (t : ℝ) : IsProbabilityMeasure (besselPairMeasure t) := by
  dsimp [besselPairMeasure]
  infer_instance

/-- The integer difference of the two independent coordinates. -/
def besselPairDifference (z : ℤ × ℤ) : ℤ := z.1 - z.2

lemma integrable_besselPairDifference_pow (m : ℕ) (t : ℝ) :
    Integrable (fun z : ℤ × ℤ => ((besselPairDifference z : ℤ) : ℝ) ^ m)
      (besselPairMeasure t) := by
  let X : ℤ × ℤ → ℝ := fun z => (z.1 : ℝ)
  let Y : ℤ × ℤ → ℝ := fun z => (z.2 : ℝ)
  have hX : Integrable (fun z => (X z) ^ m) (besselPairMeasure t) :=
    (integrable_intCast_pow_besselSquarePMF m t).comp_fst _
  have hY : Integrable (fun z => (Y z) ^ m) (besselPairMeasure t) :=
    (integrable_intCast_pow_besselSquarePMF m t).comp_snd _
  have habs : Integrable (fun z => |X z| ^ m + |Y z| ^ m)
      (besselPairMeasure t) := by
    apply Integrable.add
    · simpa only [abs_pow] using hX.abs
    · simpa only [abs_pow] using hY.abs
  apply Integrable.mono' (habs.const_mul ((2 : ℝ) ^ (m - 1)))
    (Measurable.of_discrete.aestronglyMeasurable)
  filter_upwards [] with z
  have htriangle : |(X z - Y z)| ≤ |X z| + |Y z| := abs_sub _ _
  have hpow : |X z - Y z| ^ m ≤ (|X z| + |Y z|) ^ m :=
    pow_le_pow_left₀ (abs_nonneg _) htriangle m
  have hadd : (|X z| + |Y z|) ^ m ≤
      2 ^ (m - 1) * (|X z| ^ m + |Y z| ^ m) :=
    add_pow_le (abs_nonneg _) (abs_nonneg _) m
  change |((z.1 - z.2 : ℤ) : ℝ) ^ m| ≤ _
  rw [abs_pow, Int.cast_sub]
  exact hpow.trans hadd

lemma integrable_besselPairDifference_abs_pow (m : ℕ) (t : ℝ) :
    Integrable (fun z : ℤ × ℤ => |((besselPairDifference z : ℤ) : ℝ)| ^ m)
      (besselPairMeasure t) := by
  simpa only [abs_pow] using (integrable_besselPairDifference_pow m t).abs

/-- Exact second moment `E (X-X')² = 4t²`. -/
theorem integral_besselPairDifference_sq (t : ℝ) :
    (∫ z : ℤ × ℤ, ((besselPairDifference z : ℤ) : ℝ) ^ 2 ∂besselPairMeasure t) =
      4 * t ^ 2 := by
  have h2 := integrable_intCast_pow_besselSquarePMF 2 t
  have h1 := integrable_intCast_pow_besselSquarePMF 1 t
  have h2int : (∫ z : ℤ, (z : ℝ) ^ 2 ∂(besselSquarePMF t).toMeasure) = 2 * t ^ 2 := by
    rw [PMF.integral_eq_tsum _ _ h2]
    simpa only [smul_eq_mul, besselSquarePMF_apply_toReal, mul_comm] using
      tsum_secondMoment_besselSquarePMF t
  have h1int : (∫ z : ℤ, (z : ℝ) ∂(besselSquarePMF t).toMeasure) = 0 := by
    have h1int0 : (∫ z : ℤ, (z : ℝ) ^ 1 ∂(besselSquarePMF t).toMeasure) = 0 := by
      rw [PMF.integral_eq_tsum _ _ h1]
      simpa only [pow_one, smul_eq_mul, besselSquarePMF_apply_toReal, mul_comm] using
        tsum_mean_besselSquarePMF t
    simpa only [pow_one] using h1int0
  have hprod : Integrable (fun z : ℤ × ℤ => (z.1 : ℝ) * (z.2 : ℝ))
      (besselPairMeasure t) := by
    have hsum : Integrable (fun z : ℤ × ℤ => (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)
        (besselPairMeasure t) := (h2.comp_fst _).add (h2.comp_snd _)
    apply Integrable.mono' hsum Measurable.of_discrete.aestronglyMeasurable
    filter_upwards [] with z
    change |(z.1 : ℝ) * (z.2 : ℝ)| ≤ (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2
    rw [abs_mul]
    nlinarith [sq_nonneg (|(z.1 : ℝ)| - |(z.2 : ℝ)|),
      sq_abs (z.1 : ℝ), sq_abs (z.2 : ℝ)]
  have hXint : (∫ z : ℤ × ℤ, (z.1 : ℝ) ^ 2 ∂besselPairMeasure t) = 2 * t ^ 2 := by
    change (∫ z : ℤ × ℤ, (z.1 : ℝ) ^ 2
      ∂(besselSquarePMF t).toMeasure.prod (besselSquarePMF t).toMeasure) = _
    rw [integral_prod _ (h2.comp_fst _)]
    simp [measureReal_def, h2int]
  have hYint : (∫ z : ℤ × ℤ, (z.2 : ℝ) ^ 2 ∂besselPairMeasure t) = 2 * t ^ 2 := by
    change (∫ z : ℤ × ℤ, (z.2 : ℝ) ^ 2
      ∂(besselSquarePMF t).toMeasure.prod (besselSquarePMF t).toMeasure) = _
    rw [integral_prod _ (h2.comp_snd _)]
    simp [measureReal_def, h2int]
  have hprodint : (∫ z : ℤ × ℤ, (z.1 : ℝ) * (z.2 : ℝ) ∂besselPairMeasure t) = 0 := by
    change (∫ z : ℤ × ℤ, (z.1 : ℝ) * (z.2 : ℝ)
      ∂(besselSquarePMF t).toMeasure.prod (besselSquarePMF t).toMeasure) = _
    rw [integral_prod_mul, h1int, mul_zero]
  rw [show (fun z : ℤ × ℤ => ((besselPairDifference z : ℤ) : ℝ) ^ 2) =
      (fun z => (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 -
        2 * ((z.1 : ℝ) * (z.2 : ℝ))) by
    funext z
    simp only [besselPairDifference, Int.cast_sub]
    ring]
  calc
    (∫ z : ℤ × ℤ, (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 -
        2 * ((z.1 : ℝ) * (z.2 : ℝ)) ∂besselPairMeasure t) =
        (∫ z : ℤ × ℤ, (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 ∂besselPairMeasure t) -
          ∫ z : ℤ × ℤ, 2 * ((z.1 : ℝ) * (z.2 : ℝ)) ∂besselPairMeasure t :=
      integral_sub (μ := besselPairMeasure t)
        ((h2.comp_fst _).add (h2.comp_snd _)) (hprod.const_mul 2)
    _ = 4 * t ^ 2 := by
      rw [integral_add (μ := besselPairMeasure t) (h2.comp_fst _) (h2.comp_snd _),
        integral_const_mul, hXint, hYint, hprodint]
      ring

/-- Zero-order Bessel functions are even, directly from their power series. -/
lemma besselJ_zero_neg (x : ℝ) : besselJ 0 (-x) = besselJ 0 x := by
  unfold besselJ
  apply tsum_congr
  intro m
  simp only [besselTerm, Nat.add_zero]
  rw [show -x / 2 = -(x / 2) by ring, neg_pow, pow_mul]
  simp [pow_mul]

lemma poissonArgument_neg (t u : ℝ) :
    PoissonMean.poissonArgument t (-u) = -PoissonMean.poissonArgument t u := by
  simp only [PoissonMean.poissonArgument, neg_div, Real.sin_neg]
  ring

lemma integrable_exp_besselPairDifference (t u : ℝ) :
    Integrable (fun z : ℤ × ℤ => Complex.exp
      (((besselPairDifference z : ℤ) : ℂ) * (u : ℂ) * Complex.I))
      (besselPairMeasure t) := by
  apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
  filter_upwards [] with z
  exact (norm_exp_int_mul_ofReal_mul_I (besselPairDifference z) u).le

/-- The complex characteristic function of `D = X-X'` is `J₀(a)²`. -/
theorem integral_exp_besselPairDifference (t u : ℝ) :
    (∫ z : ℤ × ℤ, Complex.exp
      (((besselPairDifference z : ℤ) : ℂ) * (u : ℂ) * Complex.I)
      ∂besselPairMeasure t) =
      (besselJ 0 (PoissonMean.poissonArgument t u) : ℂ) ^ 2 := by
  let f : ℤ → ℂ := fun x => Complex.exp ((x : ℂ) * (u : ℂ) * Complex.I)
  let g : ℤ → ℂ := fun y => Complex.exp ((y : ℂ) * (-u : ℂ) * Complex.I)
  have hfun : (fun z : ℤ × ℤ => Complex.exp
      (((besselPairDifference z : ℤ) : ℂ) * (u : ℂ) * Complex.I)) =
      (fun z => f z.1 * g z.2) := by
    funext z
    dsimp [f, g, besselPairDifference]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfun]
  change (∫ z : ℤ × ℤ, f z.1 * g z.2
    ∂(besselSquarePMF t).toMeasure.prod (besselSquarePMF t).toMeasure) = _
  rw [integral_prod_mul]
  dsimp [f, g]
  rw [← Complex.ofReal_neg]
  rw [integral_exp_int_mul_besselSquarePMF, integral_exp_int_mul_besselSquarePMF,
    poissonArgument_neg, besselJ_zero_neg, pow_two]

/-- The real cosine characteristic function of the independent difference. -/
theorem integral_cos_besselPairDifference (t u : ℝ) :
    (∫ z : ℤ × ℤ, Real.cos (u * ((besselPairDifference z : ℤ) : ℝ))
      ∂besselPairMeasure t) = besselJ 0 (PoissonMean.poissonArgument t u) ^ 2 := by
  have hInt := integrable_exp_besselPairDifference t u
  have hre := integral_re hInt
  change (∫ z : ℤ × ℤ, (Complex.exp
      (((besselPairDifference z : ℤ) : ℂ) * (u : ℂ) * Complex.I)).re
      ∂besselPairMeasure t) =
    (∫ z : ℤ × ℤ, Complex.exp
      (((besselPairDifference z : ℤ) : ℂ) * (u : ℂ) * Complex.I)
      ∂besselPairMeasure t).re at hre
  rw [integral_exp_besselPairDifference] at hre
  have hleft : (fun z : ℤ × ℤ => (Complex.exp
      (((besselPairDifference z : ℤ) : ℂ) * (u : ℂ) * Complex.I)).re) =
      (fun z => Real.cos (u * ((besselPairDifference z : ℤ) : ℝ))) := by
    funext z
    rw [show (((besselPairDifference z : ℤ) : ℂ) * (u : ℂ) * Complex.I) =
      (((u * ((besselPairDifference z : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) by
      push_cast
      ring]
    simp [Complex.exp_re]
  rw [hleft] at hre
  calc
    _ = ((besselJ 0 (PoissonMean.poissonArgument t u) : ℂ) ^ 2).re := hre
    _ = _ := by norm_cast

end LargestTypicalDegrees
