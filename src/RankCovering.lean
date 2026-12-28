/-
Finite stochastic covering and adjacent-rank conditional means.  The covering
relation is an actual insertion of one site, not merely stochastic domination.
No strong-Rayleigh implication is asserted in this file.
-/
import CoveringConcentration
import StrongRayleighRankMGF

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase7

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `S` covers `T` in the Boolean lattice by one inserted site. -/
def CoversByOne (S T : Finset ι) : Prop := ∃ i, i ∉ T ∧ S = insert i T

/-- A PMF coupling supported on one-site Boolean covers, with prescribed first
and second marginals. -/
def PMFCovering (ν ρ : PMF (Finset ι)) : Prop :=
  ∃ π : PMF (Finset ι × Finset ι),
    π.map Prod.fst = ν ∧ π.map Prod.snd = ρ ∧
      ∀ z, π z ≠ 0 → CoversByOne z.1 z.2

lemma abs_le_sum_abs {α : Type*} [Fintype α] (f : α → ℝ) (x : α) :
    |f x| ≤ ∑ y, |f y| := by
  exact Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x)

section Measurable

variable [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]

/-- A one-site covering coupling bounds every Lipschitz functional's two
expectations.  This is a theorem about an explicitly supplied coupling. -/
theorem abs_integral_sub_integral_le_of_PMFCovering {ν ρ : PMF (Finset ι)}
    (hcover : PMFCovering ν ρ) (f : Finset ι → ℝ)
    (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1) :
    |(∫ S, f S ∂ν.toMeasure) - ∫ S, f S ∂ρ.toMeasure| ≤ 1 := by
  rcases hcover with ⟨π, hfst, hsnd, hsupported⟩
  have hfst' : π.toMeasure.map Prod.fst = ν.toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_of_finite _), hfst]
  have hsnd' : π.toMeasure.map Prod.snd = ρ.toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_of_finite _), hsnd]
  have hr : ∀ᵐ z ∂π.toMeasure, |f z.1 - f z.2| ≤ 1 := by
    rw [MeasureTheory.ae_iff, PMF.toMeasure_apply_eq_tsum]
    apply ENNReal.tsum_eq_zero.mpr
    intro z
    by_cases hz : |f z.1 - f z.2| ≤ 1
    · simp [hz]
    · have hz0 : π z = 0 := by
        by_contra hn
        exact hz (hf z.1 z.2 (hsupported z hn))
      simp [hz, hz0]
  exact abs_integral_sub_integral_le_of_coupling hfst' hsnd'
    (measurable_of_finite f) (fun S => abs_le_sum_abs f S) hr

end Measurable

/-- Positive-mass rank event, expressed directly on configurations. -/
def HasRankMass (p : PMF (Finset ι)) (k : ℕ) : Prop :=
  ∃ S : Finset ι, S.card = k ∧ S ∈ p.support

/-- The actual configuration law conditioned on having rank `k`. -/
noncomputable def cardConditionPMF (p : PMF (Finset ι)) (k : ℕ)
    (hk : HasRankMass p k) : PMF (Finset ι) :=
  p.filter {S | S.card = k} hk

/-- Conditional mean on a rank stratum.  The value on a zero-mass stratum is
zero by convention only; the covering theorem below never uses that value. -/
noncomputable def rankConditionalMean (p : PMF (Finset ι)) (f : Finset ι → ℝ)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    (k : ℕ) : ℝ := by
  classical
  exact if hk : HasRankMass p k then
    ∫ S, f S ∂(cardConditionPMF p k hk).toMeasure else 0

/-- Covering between every pair of adjacent positive-mass rank strata. -/
def AdjacentRankCover (p : PMF (Finset ι)) : Prop :=
  ∀ (k : ℕ) (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k),
    PMFCovering (cardConditionPMF p (k + 1) hk1) (cardConditionPMF p k hk0)

/-- **Adjacent-rank covering implies Lipschitz conditional means.**  This is
Proposition 2.3 to Lemma 4.3 of Pemantle--Peres, with the covering relation
left explicit rather than inferred from strong Rayleigh. -/
theorem abs_rankConditionalMean_succ_sub_le_of_cover {p : PMF (Finset ι)}
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    (hcover : AdjacentRankCover p) (f : Finset ι → ℝ)
    (hf : ∀ S T, CoversByOne S T → |f S - f T| ≤ 1)
    (k : ℕ) (hk1 : HasRankMass p (k + 1)) (hk0 : HasRankMass p k) :
    |rankConditionalMean p f (k + 1) - rankConditionalMean p f k| ≤ 1 := by
  rw [rankConditionalMean, dif_pos hk1, rankConditionalMean, dif_pos hk0]
  exact abs_integral_sub_integral_le_of_PMFCovering (hcover k hk1 hk0) f hf

/-- A positive-mass rank event is exactly an atom of nonzero mass in the
cardinality pushforward. -/
lemma hasRankMass_iff_totalCountPMF_ne_zero (p : PMF (Finset ι)) (k : ℕ) :
    HasRankMass p k ↔ totalCountPMF p k ≠ 0 := by
  constructor
  · rintro ⟨S, hcard, hS⟩ hzero
    rw [totalCountPMF, PMF.map_apply] at hzero
    have h := ENNReal.tsum_eq_zero.mp hzero S
    rw [if_pos hcard.symm] at h
    exact ((PMF.mem_support_iff p S).mp hS) h
  · intro hk
    by_contra h
    have hzero : ∀ S : Finset ι, S.card = k → p S = 0 := by
      intro S hcard
      rw [PMF.apply_eq_zero_iff]
      intro hsupp
      exact h ⟨S, hcard, hsupp⟩
    apply hk
    rw [totalCountPMF, PMF.map_apply]
    apply ENNReal.tsum_eq_zero.mpr
    intro S
    by_cases hcard : k = S.card
    · rw [if_pos hcard]
      exact hzero S hcard.symm
    · rw [if_neg hcard]

end LargestTypicalDegrees.Concentration.Phase7
