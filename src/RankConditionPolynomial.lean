/-
Identification of normalized rank polynomials with actual PMF rank conditionals.
-/
import AdjacentRankStability
import ConditionalNegativeAssociation

open scoped BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration.Phase7

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open MvPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]

lemma integral_rankEventWeight_mul (p : PMF (Finset ι)) (k : ℕ)
    (f : Finset ι → ℝ) :
    (∫ S, eventWeight {S : Finset ι | S.card = k} S * f S ∂p.toMeasure) =
      ∑ S : Finset ι, if S.card = k then configurationWeight p S * f S else 0 := by
  rw [PMF.integral_eq_sum]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hcard : S.card = k <;>
    simp [eventWeight, hcard, smul_eq_mul, configurationWeight]

lemma integral_rankEventWeight_one (p : PMF (Finset ι)) (k : ℕ) :
    (∫ S, eventWeight {S : Finset ι | S.card = k} S ∂p.toMeasure) = rankMass p k := by
  simpa [rankMass] using integral_rankEventWeight_mul p k (fun _ => 1)

lemma generating_cardConditionPMF (p : PMF (Finset ι)) (k : ℕ)
    (hk : HasRankMass p k) (z : ι → ℝ) :
    configurationGenerating (cardConditionPMF p k hk) z =
      (rankMass p k)⁻¹ * MvPolynomial.eval z (rankConfigurationPolynomial p k) := by
  have h := integral_filter_eq_ratio p {S : Finset ι | S.card = k} hk
    (fun S => ∏ i ∈ S, z i)
  rw [integral_rankEventWeight_mul, integral_rankEventWeight_one] at h
  have heval : MvPolynomial.eval z (rankConfigurationPolynomial p k) =
      ∑ S : Finset ι, if S.card = k then
        configurationWeight p S * ∏ i ∈ S, z i else 0 := eval_rankConfigurationPolynomial p k z
  change (∫ S, (∏ i ∈ S, z i) ∂(cardConditionPMF p k hk).toMeasure) = _ at h
  have hint : (∫ S, (∏ i ∈ S, z i) ∂(cardConditionPMF p k hk).toMeasure) =
      configurationGenerating (cardConditionPMF p k hk) z := by
    rw [PMF.integral_eq_sum]
    rfl
  calc
    configurationGenerating (cardConditionPMF p k hk) z =
        (∫ S, (∏ i ∈ S, z i) ∂(cardConditionPMF p k hk).toMeasure) := hint.symm
    _ = (∑ S : Finset ι, if S.card = k then
        configurationWeight p S * ∏ i ∈ S, z i else 0) / rankMass p k := h
    _ = (rankMass p k)⁻¹ * MvPolynomial.eval z (rankConfigurationPolynomial p k) := by
      rw [heval]
      ring

/-- The normalized rank polynomial is exactly the generating polynomial of the
actual rank-conditional PMF, with the auxiliary variable adjoined. -/
theorem normalizedRankPolynomialOn_eq_cardCondition (p : PMF (Finset ι)) (k : ℕ)
    (hk : HasRankMass p k) :
    normalizedRankPolynomialOn p k hk =
      MvPolynomial.rename Option.some (configurationPolynomial (cardConditionPMF p k hk)) := by
  apply MvPolynomial.funext
  intro z
  simp only [normalizedRankPolynomialOn, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    rankPolynomialOn, MvPolynomial.eval_rename, eval_configurationPolynomial]
  rw [generating_cardConditionPMF]

/-- The normalized mixture is literally built from the two adjacent
rank-conditional configuration polynomials. -/
theorem normalizedAdjacentRankMixture_eq_cardCondition (p : PMF (Finset ι)) (k : ℕ)
    (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k) :
    normalizedAdjacentRankMixture p k hk1 hk0 =
      MvPolynomial.X none * MvPolynomial.rename Option.some
        (configurationPolynomial (cardConditionPMF p k hk0)) +
      MvPolynomial.rename Option.some
        (configurationPolynomial (cardConditionPMF p (k + 1) hk1)) := by
  simp only [normalizedAdjacentRankMixture, normalizedRankPolynomialOn_eq_cardCondition]

end LargestTypicalDegrees.Concentration.Phase7
