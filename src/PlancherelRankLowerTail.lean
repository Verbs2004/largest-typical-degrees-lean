/-
A direct exponential lower-tail bound for the actual Poissonized rank.

The proof uses only the exact Poisson exponential series.  It avoids
factorial-tail estimates and does not use the BOO law identification.
-/
import PlancherelGoodEventProbability

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.Poissonized
open LargestTypicalDegrees.PlancherelMaya

local instance instRankTailAllYoungDiagramsMeasurableSpace :
    MeasurableSpace AllYoungDiagrams := ⊤
local instance instRankTailAllYoungDiagramsDiscreteMeasurableSpace :
    DiscreteMeasurableSpace AllYoungDiagrams := ⟨fun _s => trivial⟩

/-- The exact Poisson generating series at an arbitrary real logarithmic
parameter. -/
theorem hasSum_poissonWeight_mul_exp (r : ℝ≥0) (u : ℝ) :
    HasSum (fun n : ℕ => poissonWeight r n * Real.exp (u * (n : ℝ)))
      (Real.exp ((r : ℝ) * (Real.exp u - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp
    ((r : ℝ) * Real.exp u)).mul_left (Real.exp (-(r : ℝ)))
  have hfun : (fun n : ℕ => poissonWeight r n * Real.exp (u * (n : ℝ))) =
      (fun n : ℕ => Real.exp (-(r : ℝ)) *
        (((r : ℝ) * Real.exp u) ^ n / (n !))) := by
    funext n
    unfold poissonWeight
    rw [mul_pow, ← Real.exp_nat_mul]
    have hexp : Real.exp (u * (n : ℝ)) = Real.exp ((n : ℝ) * u) := by
      congr 1
      ring
    rw [hexp]
    ring
  rw [hfun]
  have heq : Real.exp (-(r : ℝ)) * NormedSpace.exp ((r : ℝ) * Real.exp u) =
      Real.exp ((r : ℝ) * (Real.exp u - 1)) := by
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    congr 1
    ring
  rw [heq] at h
  exact h

/-- Finite lower-tail PMF mass is the finite sum of Poisson weights. -/
theorem measureReal_poissonRankPMF_Iio (r : ℝ≥0) (N : ℕ) :
    (poissonRankPMF r).toMeasure.real {n : ℕ | n < N} =
      ∑ n ∈ Finset.range N, poissonWeight r n := by
  have hset : {n : ℕ | n < N} = (Finset.range N : Set ℕ) := by
    ext n
    simp
  rw [hset, measureReal_def, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum (fun n _ => PMF.apply_ne_top _ _)]
  apply Finset.sum_congr rfl
  intro n hn
  rw [poissonRankPMF_apply, ENNReal.toReal_ofReal (poissonWeight_nonneg r n)]

/-- **Poisson lower-tail Chernoff bound at parameter `-1`.** -/
theorem measureReal_poissonRankPMF_Iio_le (r : ℝ≥0) (N : ℕ) :
    (poissonRankPMF r).toMeasure.real {n : ℕ | n < N} ≤
      Real.exp ((N : ℝ) + (r : ℝ) * (Real.exp (-1) - 1)) := by
  let g : ℕ → ℝ := fun n => poissonWeight r n * Real.exp (-(n : ℝ))
  have hg : HasSum g (Real.exp ((r : ℝ) * (Real.exp (-1) - 1))) := by
    apply (hasSum_poissonWeight_mul_exp r (-1)).congr
    intro n
    dsimp [g]
    congr 2
    ring
  rw [measureReal_poissonRankPMF_Iio]
  calc
    (∑ n ∈ Finset.range N, poissonWeight r n) ≤
        ∑ n ∈ Finset.range N, Real.exp (N : ℝ) * g n := by
      apply Finset.sum_le_sum
      intro n hn
      have hnN : n < N := Finset.mem_range.mp hn
      have hnn : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN.le
      have he : 1 ≤ Real.exp ((N : ℝ) - (n : ℝ)) := by
        apply Real.one_le_exp
        linarith
      have hw := poissonWeight_nonneg r n
      have he' : poissonWeight r n ≤ poissonWeight r n *
          Real.exp ((N : ℝ) - (n : ℝ)) := by
        simpa using mul_le_mul_of_nonneg_left he hw
      apply he'.trans_eq
      dsimp [g]
      rw [show ((N : ℝ) - (n : ℝ)) = (N : ℝ) + (-(n : ℝ)) by ring,
        Real.exp_add]
      ring
    _ = Real.exp (N : ℝ) * ∑ n ∈ Finset.range N, g n := by
      rw [Finset.mul_sum]
    _ ≤ Real.exp (N : ℝ) * ∑' n : ℕ, g n := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact hg.summable.sum_le_tsum (Finset.range N)
        (fun n _ => mul_nonneg (poissonWeight_nonneg r n) (Real.exp_pos _).le)
    _ = Real.exp ((N : ℝ) + (r : ℝ) * (Real.exp (-1) - 1)) := by
      rw [hg.tsum_eq, ← Real.exp_add]

/-- Transport of the lower-tail estimate to the actual ranked Plancherel law. -/
theorem measureReal_rankedLowRankAt_le_exp (t : ℝ≥0) (N : ℕ)
    (hN : goodEventRadius (t : ℝ) = N) :
    (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real (RankedLowRankAt (t : ℝ)) ≤
      Real.exp ((N : ℝ) + ((t : ℝ) ^ 2) * (Real.exp (-1) - 1)) := by
  let μ := (poissonizedPlancherelPMF (t ^ 2)).toMeasure
  have hset : RankedLowRankAt (t : ℝ) = Sigma.fst ⁻¹' {n : ℕ | n < N} := by
    ext Λ
    simp only [RankedLowRankAt, Set.mem_setOf_eq, Set.mem_preimage]
    rw [hN]
    change (Λ.2.1.card < N) ↔ (Λ.1 < N)
    rw [show Λ.2.1.card = Λ.1 from Λ.2.2]
  have hmap : Measure.map Sigma.fst μ = (poissonRankPMF (t ^ 2)).toMeasure := by
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, map_fst_poissonizedPlancherelPMF]
  rw [hset]
  calc
    μ.real (Sigma.fst ⁻¹' {n : ℕ | n < N}) =
        (Measure.map Sigma.fst μ).real {n : ℕ | n < N} :=
      (map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete).symm
    _ = (poissonRankPMF (t ^ 2)).toMeasure.real {n : ℕ | n < N} := by rw [hmap]
    _ ≤ Real.exp ((N : ℝ) + (t : ℝ) ^ 2 * (Real.exp (-1) - 1)) := by
      convert measureReal_poissonRankPMF_Iio_le (t ^ 2) N using 1 <;> norm_num

/-- The exponential factor `exp (-1)` is at most one half. -/
lemma exp_neg_one_le_half : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h := one_div_le_one_div_of_le (show (0 : ℝ) < 2 by norm_num) he
  simpa only [Real.exp_neg, one_div] using h

/-- A convenient `exp (-t)` bound whenever the cutoff is at most `t^2/4`. -/
theorem measureReal_rankedLowRankAt_le_exp_neg (t : ℝ≥0) (ht : 4 ≤ (t : ℝ))
    (hN : (goodEventRadius (t : ℝ) : ℝ) ≤ (t : ℝ) ^ 2 / 4) :
    (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real (RankedLowRankAt (t : ℝ)) ≤
      Real.exp (-(t : ℝ)) := by
  have h := measureReal_rankedLowRankAt_le_exp t (goodEventRadius (t : ℝ)) rfl
  apply h.trans
  apply Real.exp_le_exp.mpr
  have he := exp_neg_one_le_half
  have ht0 : 0 ≤ (t : ℝ) := by positivity
  have ht2 : 4 * (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- Elementary polynomial comparison `exp (-t) ≤ 10^10 / t^10` for `t ≥ 10`. -/
theorem exp_neg_le_ten_pow_div_pow_ten {t : ℝ} (ht : 10 ≤ t) :
    Real.exp (-t) ≤ (10 : ℝ) ^ 10 / t ^ 10 := by
  have ht0 : 0 < t := by linarith
  have hx : t / 10 ≤ Real.exp (t / 10) := by
    have h := Real.add_one_le_exp (t / 10)
    linarith
  have hx0 : 0 ≤ t / 10 := by positivity
  have hpow : (t / 10) ^ 10 ≤ (Real.exp (t / 10)) ^ 10 :=
    pow_le_pow_left₀ hx0 hx 10
  have hexp : (Real.exp (t / 10)) ^ 10 = Real.exp t := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at hpow
  have hR : (10 : ℝ) ^ 10 / t ^ 10 = ((t / 10) ^ 10)⁻¹ := by
    rw [div_pow]
    field_simp
  rw [Real.exp_neg, hR]
  exact (inv_le_inv₀ (Real.exp_pos t) (by positivity)).2 hpow

/-- Final explicit polynomial form of the low-rank estimate. -/
theorem measureReal_rankedLowRankAt_le_ten_pow (t : ℝ≥0) (ht : 10 ≤ (t : ℝ))
    (hN : (goodEventRadius (t : ℝ) : ℝ) ≤ (t : ℝ) ^ 2 / 4) :
    (poissonizedPlancherelPMF (t ^ 2)).toMeasure.real (RankedLowRankAt (t : ℝ)) ≤
      (10 : ℝ) ^ 10 / (t : ℝ) ^ 10 := by
  exact (measureReal_rankedLowRankAt_le_exp_neg t (by linarith) hN).trans
    (exp_neg_le_ten_pow_div_pow_ten ht)

end LargestTypicalDegrees.Concentration
