/-
Fixed-rank strong-Rayleigh weights form a pairwise Feder--Mihail class.
-/
import RayleighConditioning

open scoped BigOperators ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration.Phase16

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma weightMoment_condOne_left (μ : Finset ι → ℝ) (i j : ι) :
    weightMoment (weightCondOne i μ) (weightInd j) = weightA μ i j (fun _ => 1) := by
  rw [weightA_one]
  unfold weightMoment weightCondOne weightInd
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

lemma weightMoment_condZero_left (μ : Finset ι → ℝ) (i j : ι) :
    weightMoment (weightCondZero i μ) (weightInd j) = weightC μ i j (fun _ => 1) := by
  rw [weightC_one]
  unfold weightMoment weightCondZero weightInd
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

lemma weightMass_condOne_eq_A_add_B (μ : Finset ι → ℝ) (i j : ι) :
    weightMass (weightCondOne i μ) = weightA μ i j (fun _ => 1) + weightB μ i j (fun _ => 1) := by
  rw [weightA_one, weightB_one]
  unfold weightMass weightCondOne
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

lemma weightMass_condZero_eq_C_add_D (μ : Finset ι → ℝ) (i j : ι) :
    weightMass (weightCondZero i μ) = weightC μ i j (fun _ => 1) + weightD μ i j (fun _ => 1) := by
  rw [weightC_one, weightD_one]
  unfold weightMass weightCondZero
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

/-- The integrated cross-multiplied pairwise condition follows from the
four-stratum Rayleigh comparison at the all-ones point. -/
theorem weightPairwiseNC_of_rayleighNonnegative {μ : Finset ι → ℝ}
    (h : RayleighNonnegative μ) : WeightPairwiseNC μ := by
  intro i j hij
  have H := h i j hij (fun _ => 1) (fun _ => zero_le_one)
  unfold weightBelow
  rw [weightMoment_condOne_left, weightMoment_condZero_left,
    weightMass_condOne_eq_A_add_B, weightMass_condZero_eq_C_add_D]
  nlinarith only [H]

/-- All weights obtained from `μ` by finitely many raw coordinate pins. -/
inductive WeightPinning (μ : Finset ι → ℝ) : (Finset ι → ℝ) → Prop
  | root : WeightPinning μ μ
  | zero (e : ι) {ν : Finset ι → ℝ} : WeightPinning μ ν → WeightPinning μ (weightCondZero e ν)
  | one (e : ι) {ν : Finset ι → ℝ} : WeightPinning μ ν → WeightPinning μ (weightCondOne e ν)

lemma rayleighNonnegative_of_weightPinning {μ ν : Finset ι → ℝ}
    (hbase : RayleighNonnegative μ) (h : WeightPinning μ ν) : RayleighNonnegative ν := by
  induction h with
  | root => exact hbase
  | zero e h ih => exact rayleighNonnegative_condZero ih e
  | one e h ih => exact rayleighNonnegative_condOne ih e

lemma nonneg_of_weightPinning {μ ν : Finset ι → ℝ}
    (hbase : ∀ S, 0 ≤ μ S) (h : WeightPinning μ ν) : ∀ S, 0 ≤ ν S := by
  induction h with
  | root => exact hbase
  | zero e h ih => exact weightCondZero_nonneg ih e
  | one e h ih => exact weightCondOne_nonneg ih e

lemma fixedRank_of_weightPinning {d : ℕ} {μ ν : Finset ι → ℝ}
    (hbase : WeightFixedRank d μ) (h : WeightPinning μ ν) : WeightFixedRank d ν := by
  induction h with
  | root => exact hbase
  | zero e h ih =>
      intro S hS
      apply ih S
      by_cases he : e ∈ S <;> simp [weightCondZero, he] at hS <;> exact hS
  | one e h ih =>
      intro S hS
      apply ih S
      by_cases he : e ∈ S <;> simp [weightCondOne, he] at hS <;> exact hS

/-- The raw-pinning closure of a nonnegative fixed-rank strong-Rayleigh weight
is a pairwise Feder--Mihail class. -/
noncomputable def weightPinningClass {d : ℕ} (μ : Finset ι → ℝ)
    (hμ : ∀ S, 0 ≤ μ S) (hrank : WeightFixedRank d μ)
    (hSR : StrongRayleighRealPolynomial (weightPolynomial μ)) : WeightPairwiseClass ι d where
  mem := WeightPinning μ
  nonneg := fun ν hν => nonneg_of_weightPinning hμ hν
  fixedRank := fun ν hν => fixedRank_of_weightPinning hrank hν
  closed_zero := fun ν hν e => WeightPinning.zero e hν
  closed_one := fun ν hν e => WeightPinning.one e hν
  pairwise := fun ν hν => weightPairwiseNC_of_rayleighNonnegative
    (rayleighNonnegative_of_weightPinning (rayleighNonnegative_of_strongRayleigh hμ hSR) hν)

/-- Full negative association for a fixed-rank strong-Rayleigh configuration
law, using the accepted finite homogeneous Feder--Mihail component. -/
theorem negativeAssociation_of_strongRayleigh_fixedRank {d : ℕ}
    {mι : MeasurableSpace (Finset ι)} [MeasurableSingletonClass (Finset ι)]
    (p : PMF (Finset ι)) (hrank : WeightFixedRank d (configurationWeight p))
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p)) :
    NegativeAssociation p := by
  have hweight : StrongRayleighRealPolynomial (weightPolynomial (configurationWeight p)) := by
    simpa only [weightPolynomial, configurationPolynomial] using hSR
  let C := weightPinningClass (configurationWeight p) (configurationWeight_nonneg p) hrank hweight
  exact negativeAssociation_of_weightPairwiseClass C WeightPinning.root

end LargestTypicalDegrees.Concentration.Phase16
