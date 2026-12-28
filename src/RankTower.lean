/-
The tower identity for rank-conditional means, including the global extension
constructed from contiguous support.
-/
import ConditionalNegativeAssociation
import RankConditionalConcentration

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase7

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]

lemma integral_filter_mul_eventWeight (p : PMF (Finset ι)) (E : Set (Finset ι))
    (h : ∃ S, S ∈ E ∧ S ∈ p.support) (f : Finset ι → ℝ) :
    (∫ S, eventWeight E S ∂p.toMeasure) * ∫ S, f S ∂(p.filter E h).toMeasure =
      ∫ S, eventWeight E S * f S ∂p.toMeasure := by
  rw [integral_filter_eq_ratio]
  have hm := (integral_eventWeight_pos p E h).ne'
  field_simp

/-- Weighted conditional means on one configuration-fiber are the original
weighted functional, including the zero-mass case. -/
lemma sum_fiber_mul_rankConditionalMean (p : PMF (Finset ι)) (f : Finset ι → ℝ)
    (k : ℕ) :
    (∑ S ∈ Finset.univ.filter (fun S => S.card = k),
      (p S).toReal * rankConditionalMean p f k) =
    ∑ S ∈ Finset.univ.filter (fun S => S.card = k), (p S).toReal * f S := by
  classical
  by_cases hk : HasRankMass p k
  · have hid := integral_filter_mul_eventWeight p {S | S.card = k} hk f
    rw [rankConditionalMean, dif_pos hk, ← Finset.sum_mul]
    simpa only [PMF.integral_eq_sum, smul_eq_mul, eventWeight, Finset.sum_filter,
      cardConditionPMF, Set.mem_setOf_eq, mul_ite, ite_mul, mul_one, mul_zero,
      one_mul, zero_mul] using hid
  · rw [rankConditionalMean, dif_neg hk]
    simp only [mul_zero, Finset.sum_const_zero]
    symm
    apply Finset.sum_eq_zero
    intro S hS
    have hcard : S.card = k := (Finset.mem_filter.mp hS).2
    have hp : p S = 0 := by
      rw [PMF.apply_eq_zero_iff]
      intro hsupp
      exact hk ⟨S, hcard, hsupp⟩
    simp [hp]

/-- The extended conditional mean agrees on every configuration of positive
mass. -/
lemma integral_extendedRankConditionalMean_comp_card
    (p : PMF (Finset ι)) (f : Finset ι → ℝ) :
    (∫ S, extendedRankConditionalMean p f S.card ∂p.toMeasure) =
      ∫ S, rankConditionalMean p f S.card ∂p.toMeasure := by
  classical
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hp : p S = 0
  · simp [hp]
  · have hk : HasRankMass p S.card := ⟨S, rfl, (PMF.mem_support_iff _ _).mpr hp⟩
    rw [extendedRankConditionalMean_eq_of_hasRankMass f hk]

/-- **Tower identity.**  The expectation of the extended conditional-rank mean
under the actual count pushforward is the original configuration expectation. -/
theorem integral_extendedRankConditionalMean_eq (p : PMF (Finset ι))
    (f : Finset ι → ℝ) :
    (∫ k, extendedRankConditionalMean p f k ∂(totalCountPMF p).toMeasure) =
      ∫ S, f S ∂p.toMeasure := by
  classical
  rw [integral_totalCountPMF_fun, integral_extendedRankConditionalMean_comp_card]
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum]
  let rankOf : Finset ι → Fin (Fintype.card ι + 1) := fun S =>
    ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_univ S)⟩
  have hfiber := Finset.sum_fiberwise Finset.univ rankOf (fun S =>
    (p S).toReal * rankConditionalMean p f S.card)
  have hfiberF := Finset.sum_fiberwise Finset.univ rankOf (fun S => (p S).toReal * f S)
  have hrank (S : Finset ι) (j : Fin (Fintype.card ι + 1)) :
      rankOf S = j ↔ S.card = j.1 := by
    dsimp [rankOf]
    exact Fin.ext_iff
  calc
    (∑ S, (p S).toReal * rankConditionalMean p f S.card) =
        ∑ j : Fin (Fintype.card ι + 1), ∑ S ∈ Finset.univ with rankOf S = j,
          (p S).toReal * rankConditionalMean p f S.card := hfiber.symm
    _ = ∑ j : Fin (Fintype.card ι + 1), ∑ S ∈ Finset.univ with rankOf S = j,
          (p S).toReal * rankConditionalMean p f j.1 := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro S hS
      rw [(hrank S j).mp (by simpa using hS)]
    _ = ∑ j : Fin (Fintype.card ι + 1), ∑ S ∈ Finset.univ with rankOf S = j,
          (p S).toReal * f S := by
      apply Finset.sum_congr rfl
      intro j hj
      have h := sum_fiber_mul_rankConditionalMean p f j.1
      simpa only [hrank] using h
    _ = ∑ S, (p S).toReal * f S := hfiberF

/-- MGF bound for conditional-rank means centered at the actual configuration
expectation. -/
theorem mgf_extendedRankConditionalMean_centered_le {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hcover : AdjacentRankCover p) (f : Finset ι → ℝ)
    (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    mgf (extendedRankConditionalMean p f) (totalCountPMF p).toMeasure t ≤
      Real.exp (t * (∫ S, f S ∂p.toMeasure) + totalCountMean p * poissonExpKernel t) := by
  rw [← integral_extendedRankConditionalMean_eq]
  exact mgf_extendedRankConditionalMean_le hSR hcover f hf ht

/-- Bernstein tail for conditional-rank means centered at the actual
configuration expectation. -/
theorem measureReal_extendedRankConditionalMean_centered_ge_le_bernstein
    {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hcover : AdjacentRankCover p) (f : Finset ι → ℝ)
    (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1)
    (hμ : 0 < totalCountMean p) {ε : ℝ} (hε : 0 ≤ ε) :
    (totalCountPMF p).toMeasure.real {k | ε ≤ extendedRankConditionalMean p f k -
      (∫ S, f S ∂p.toMeasure)} ≤
    Real.exp (-ε ^ 2 / (8 * (totalCountMean p + ε))) := by
  rw [← integral_extendedRankConditionalMean_eq]
  exact measureReal_extendedRankConditionalMean_ge_le_bernstein
    hSR hcover f hf hμ hε


/-- Two-sided Bernstein concentration of the extended conditional-rank mean,
centered at the actual configuration expectation. -/
theorem measureReal_abs_extendedRankConditionalMean_le_two_mul_bernstein
    {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p))
    (hcover : AdjacentRankCover p) (f : Finset ι → ℝ)
    (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1)
    (hμ : 0 < totalCountMean p) {ε : ℝ} (hε : 0 ≤ ε) :
    (totalCountPMF p).toMeasure.real {k | ε ≤ |extendedRankConditionalMean p f k -
      (∫ S, f S ∂p.toMeasure)|} ≤
    2 * Real.exp (-ε ^ 2 / (8 * (totalCountMean p + ε))) := by
  rw [← integral_extendedRankConditionalMean_eq]
  exact measureReal_abs_rank_totalCountPMF_le_two_mul_bernstein hSR _
    (abs_extendedRankConditionalMean_succ_sub_le
      (rankSupportContiguous_of_strongRayleigh hSR) hcover f hf) hμ hε

end LargestTypicalDegrees.Concentration.Phase7
