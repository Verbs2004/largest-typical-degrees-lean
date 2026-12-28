/-
PMF form of finite Strassen coupling, and its Boolean one-rank covering
specialization.
-/
import HomogeneousCovering
import FiniteStrassen

open scoped BigOperators ENNReal
open Finset

namespace LargestTypicalDegrees.Concentration.Phase9

open LargestTypicalDegrees.Concentration.Phase7

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A PMF coupling supported on a prescribed relation. -/
def PMFRelationCoupling (r : α → α → Prop) (ν ρ : PMF α) : Prop :=
  ∃ π : PMF (α × α),
    π.map Prod.fst = ν ∧ π.map Prod.snd = ρ ∧
      ∀ z, π z ≠ 0 → r z.1 z.2

lemma pmf_sum_toReal (p : PMF α) : ∑ x, (p x).toReal = 1 := by
  calc
    (∑ x, (p x).toReal) = (∑ x, p x).toReal :=
      (ENNReal.toReal_sum (fun x _hx => p.apply_ne_top x)).symm
    _ = (∑' x, p x).toReal := by rw [tsum_fintype]
    _ = 1 := by rw [p.tsum_coe]; simp

lemma sum_pair_ite_fst (F : (α × α) → ENNReal) (x : α) :
    (∑ z, if x = z.1 then F z else 0) = ∑ y, F (x, y) := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    (∑ x', ∑ y, if x = x' then F (x', y) else 0) =
        ∑ x', if x = x' then (∑ y, F (x', y)) else 0 := by
      apply Finset.sum_congr rfl
      intro x' _hx'
      by_cases h : x = x'
      · subst x'
        simp
      · simp [h]
    _ = ∑ y, F (x, y) := by simp

lemma sum_pair_ite_snd (F : (α × α) → ENNReal) (y : α) :
    (∑ z, if y = z.2 then F z else 0) = ∑ x, F (x, y) := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    (∑ x, ∑ y', if y = y' then F (x, y') else 0) =
        ∑ x, if y ∈ (Finset.univ : Finset α) then F (x, y) else 0 := by
      apply Finset.sum_congr rfl
      intro x _hx
      exact Finset.sum_ite_eq Finset.univ y (fun y' => F (x, y'))
    _ = ∑ x, F (x, y) := by simp

/-- **Finite Strassen monotone coupling for PMFs.**  Monotone expectations
are sufficient (and, as usual, necessary) for an order-supported coupling. -/
theorem pmfRelationCoupling_of_monotone_expectations [Preorder α]
    (ν ρ : PMF α)
    (hst : ∀ f : α → ℝ, Monotone f →
      (∑ x, (ρ x).toReal * f x) ≤ ∑ x, (ν x).toReal * f x) :
    PMFRelationCoupling (fun x y => y ≤ x) ν ρ := by
  obtain ⟨π, hπ0, hπsum, hπsupport, hπfst, hπsnd⟩ :=
    exists_supported_marginals_of_monotone_expectations
      (fun x => (ν x).toReal) (fun x => (ρ x).toReal)
      (fun x => ENNReal.toReal_nonneg) (fun x => ENNReal.toReal_nonneg)
      (pmf_sum_toReal ν) (pmf_sum_toReal ρ) hst
  let w : (α × α) → ENNReal := fun z => ENNReal.ofReal (π z)
  have hw : ∑ z, w z = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _hz => hπ0 z)]
    rw [hπsum]
    simp
  let P : PMF (α × α) := PMF.ofFintype w hw
  refine ⟨P, ?_, ?_, ?_⟩
  · apply PMF.ext
    intro x
    rw [PMF.map_apply, tsum_fintype]
    have hmain : (∑ z, if x = z.1 then P z else 0) = ν x := by
      calc
        (∑ z, if x = z.1 then P z else 0) = ∑ y, P (x, y) :=
          sum_pair_ite_fst (fun z => P z) x
        _ = ∑ y, ENNReal.ofReal (π (x, y)) := by
          simp [P, PMF.ofFintype_apply, w]
        _ = ν x := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun y _hy => hπ0 (x, y)),
            hπfst x, ENNReal.ofReal_toReal (ν.apply_ne_top x)]
    convert hmain using 1 <;> congr 1 <;> ext z <;> congr 1
  · apply PMF.ext
    intro y
    rw [PMF.map_apply, tsum_fintype]
    have hmain : (∑ z, if y = z.2 then P z else 0) = ρ y := by
      calc
        (∑ z, if y = z.2 then P z else 0) = ∑ x, P (x, y) :=
          sum_pair_ite_snd (fun z => P z) y
        _ = ∑ x, ENNReal.ofReal (π (x, y)) := by
          simp [P, PMF.ofFintype_apply, w]
        _ = ρ y := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun x _hx => hπ0 (x, y)),
            hπsnd y, ENNReal.ofReal_toReal (ρ.apply_ne_top y)]
    convert hmain using 1 <;> congr 1 <;> ext z <;> congr 1
  · intro z hz
    apply Classical.byContradiction
    intro hrel
    apply hz
    simp [P, PMF.ofFintype_apply, w, hπsupport z hrel]

end LargestTypicalDegrees.Concentration.Phase9

namespace LargestTypicalDegrees.Concentration.Phase7

open LargestTypicalDegrees.Concentration.Phase9

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Stochastic order on Boolean configurations now produces the actual order
coupling required by the accepted homogeneous covering theorem. -/
theorem pmfOrderCoupling_of_monotone_expectations {ν ρ : PMF (Finset ι)}
    (hst : ∀ f : Finset ι → ℝ,
      (∀ S T, S ⊆ T → f S ≤ f T) →
      (∑ S, (ρ S).toReal * f S) ≤ ∑ S, (ν S).toReal * f S) :
    PMFOrderCoupling ν ρ := by
  obtain ⟨π, hfst, hsnd, hsupported⟩ :=
    pmfRelationCoupling_of_monotone_expectations ν ρ (fun f hf => hst f hf)
  exact ⟨π, hfst, hsnd, hsupported⟩

/-- **Strassen plus homogeneity gives one-site covering.**  This is an
unconditional finite theorem: only stochastic order and the two fixed-rank
facts are hypotheses. -/
theorem pmfCovering_of_monotone_expectations_of_fixedRanks
    {ν ρ : PMF (Finset ι)} {k : ℕ}
    (hν : HasFixedRank ν (k + 1)) (hρ : HasFixedRank ρ k)
    (hst : ∀ f : Finset ι → ℝ,
      (∀ S T, S ⊆ T → f S ≤ f T) →
      (∑ S, (ρ S).toReal * f S) ≤ ∑ S, (ν S).toReal * f S) :
    PMFCovering ν ρ := by
  exact pmfCovering_of_orderCoupling_of_fixedRanks hν hρ
    (pmfOrderCoupling_of_monotone_expectations hst)

end LargestTypicalDegrees.Concentration.Phase7

namespace LargestTypicalDegrees.Concentration.Phase7

open LargestTypicalDegrees.Concentration.Phase9
open MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]

/-- Integral form of `pmfOrderCoupling_of_monotone_expectations`, matching the
expectation API used in the conditional-negative-association modules. -/
theorem pmfOrderCoupling_of_integral_monotone {ν ρ : PMF (Finset ι)}
    (hst : ∀ f : Finset ι → ℝ,
      (∀ S T, S ⊆ T → f S ≤ f T) →
      (∫ S, f S ∂ρ.toMeasure) ≤ ∫ S, f S ∂ν.toMeasure) :
    PMFOrderCoupling ν ρ := by
  apply pmfOrderCoupling_of_monotone_expectations
  intro f hf
  simpa only [PMF.integral_eq_sum, smul_eq_mul] using hst f hf

/-- Integral stochastic order plus fixed adjacent ranks gives an actual
one-site covering coupling. -/
theorem pmfCovering_of_integral_monotone_of_fixedRanks
    {ν ρ : PMF (Finset ι)} {k : ℕ}
    (hν : HasFixedRank ν (k + 1)) (hρ : HasFixedRank ρ k)
    (hst : ∀ f : Finset ι → ℝ,
      (∀ S T, S ⊆ T → f S ≤ f T) →
      (∫ S, f S ∂ρ.toMeasure) ≤ ∫ S, f S ∂ν.toMeasure) :
    PMFCovering ν ρ := by
  exact pmfCovering_of_orderCoupling_of_fixedRanks hν hρ
    (pmfOrderCoupling_of_integral_monotone hst)

end LargestTypicalDegrees.Concentration.Phase7

namespace LargestTypicalDegrees.Concentration.Phase9

open MeasureTheory

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The converse transport inequality: an order-supported coupling dominates
all monotone expectations. -/
theorem monotone_expectations_of_pmfRelationCoupling [Preorder α]
    {ν ρ : PMF α}
    (hcoupling : PMFRelationCoupling (fun x y => y ≤ x) ν ρ)
    (f : α → ℝ) (hf : Monotone f) :
    (∑ x, (ρ x).toReal * f x) ≤ ∑ x, (ν x).toReal * f x := by
  classical
  letI : MeasurableSpace α := ⊤
  letI : MeasurableSpace (α × α) := ⊤
  obtain ⟨π, hfst, hsnd, hsupported⟩ := hcoupling
  have hfst' : π.toMeasure.map Prod.fst = ν.toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_of_finite _), hfst]
  have hsnd' : π.toMeasure.map Prod.snd = ρ.toMeasure := by
    rw [PMF.toMeasure_map _ _ (measurable_of_finite _), hsnd]
  have hsndInt : (∫ y, f y ∂ρ.toMeasure) = ∫ z, f z.2 ∂π.toMeasure := by
    calc
      (∫ y, f y ∂ρ.toMeasure) = ∫ y, f y ∂(π.toMeasure.map Prod.snd) := by rw [hsnd']
      _ = ∫ z, f z.2 ∂π.toMeasure :=
        integral_map (measurable_of_finite _).aemeasurable
          (measurable_of_finite f).aestronglyMeasurable
  have hfstInt : (∫ x, f x ∂ν.toMeasure) = ∫ z, f z.1 ∂π.toMeasure := by
    calc
      (∫ x, f x ∂ν.toMeasure) = ∫ x, f x ∂(π.toMeasure.map Prod.fst) := by rw [hfst']
      _ = ∫ z, f z.1 ∂π.toMeasure :=
        integral_map (measurable_of_finite _).aemeasurable
          (measurable_of_finite f).aestronglyMeasurable
  have hle : (∫ z, f z.2 ∂π.toMeasure) ≤ ∫ z, f z.1 ∂π.toMeasure := by
    apply integral_mono_ae Integrable.of_finite Integrable.of_finite
    change ∀ᵐ z ∂π.toMeasure, f z.2 ≤ f z.1
    rw [MeasureTheory.ae_iff, PMF.toMeasure_apply_eq_tsum]
    apply ENNReal.tsum_eq_zero.mpr
    intro z
    by_cases hz : f z.2 ≤ f z.1
    · simp [hz]
    · have hzero : π z = 0 := by
        by_contra hn
        exact hz (hf (hsupported z hn))
      simp [hz, hzero]
  calc
    (∑ x, (ρ x).toReal * f x) = ∫ x, f x ∂ρ.toMeasure := by
      simp [PMF.integral_eq_sum, smul_eq_mul]
    _ = ∫ z, f z.2 ∂π.toMeasure := hsndInt
    _ ≤ ∫ z, f z.1 ∂π.toMeasure := hle
    _ = ∫ x, f x ∂ν.toMeasure := hfstInt.symm
    _ = ∑ x, (ν x).toReal * f x := by
      simp [PMF.integral_eq_sum, smul_eq_mul]

/-- **Exact finite Strassen characterization.** -/
theorem pmfRelationCoupling_iff_monotone_expectations [Preorder α]
    (ν ρ : PMF α) :
    PMFRelationCoupling (fun x y => y ≤ x) ν ρ ↔
      ∀ f : α → ℝ, Monotone f →
        (∑ x, (ρ x).toReal * f x) ≤ ∑ x, (ν x).toReal * f x := by
  constructor
  · intro h f hf
    exact monotone_expectations_of_pmfRelationCoupling h f hf
  · exact pmfRelationCoupling_of_monotone_expectations ν ρ

end LargestTypicalDegrees.Concentration.Phase9

namespace LargestTypicalDegrees.Concentration.Phase7

open LargestTypicalDegrees.Concentration.Phase9

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Boolean-order form of the exact finite Strassen characterization. -/
theorem pmfOrderCoupling_iff_monotone_expectations {ν ρ : PMF (Finset ι)} :
    PMFOrderCoupling ν ρ ↔
      ∀ f : Finset ι → ℝ,
        (∀ S T, S ⊆ T → f S ≤ f T) →
        (∑ S, (ρ S).toReal * f S) ≤ ∑ S, (ν S).toReal * f S := by
  exact pmfRelationCoupling_iff_monotone_expectations ν ρ

end LargestTypicalDegrees.Concentration.Phase7
