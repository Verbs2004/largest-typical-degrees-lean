/-
PMF bridge for the finite Feder--Mihail induction.
-/
import WeightFederMihail

open scoped BigOperators ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration.Phase16

open LargestTypicalDegrees.Concentration
open LargestTypicalDegrees.Concentration.Phase6
open LargestTypicalDegrees.Concentration.Phase7

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The integrated `DependsOn` convention implies the membership-wise form
used by the weight induction. -/
lemma weightDependsOn_of_integrated {A : Finset ι} {f : Finset ι → ℝ}
    (hf : Phase7.DependsOn A f) : WeightDependsOn A f := by
  intro S T hEq
  calc
    f S = f (S ∩ A) := hf S
    _ = f (T ∩ A) := by
      congr 1
      ext i
      by_cases hi : i ∈ A
      · have hmem := hEq i hi
        simp only [Finset.mem_inter, hi, and_true]
        exact hmem
      · simp [hi]
    _ = f T := (hf T).symm

/-- Division-free covariance of actual PMF weights is ordinary centered
covariance, because the weights have total mass one. -/
lemma weightCov_configurationWeight {mι : MeasurableSpace (Finset ι)}
    [MeasurableSingletonClass (Finset ι)] (p : PMF (Finset ι)) (f g : Finset ι → ℝ) :
    weightCov (configurationWeight p) f g =
      (∫ S, f S * g S ∂p.toMeasure) -
        (∫ S, f S ∂p.toMeasure) * ∫ S, g S ∂p.toMeasure := by
  have hInt (u : Finset ι → ℝ) :
      (∑ S, configurationWeight p S * u S) = ∫ S, u S ∂p.toMeasure := by
    simp only [PMF.integral_eq_sum, configurationWeight, smul_eq_mul]
  have hfg : (∑ S, configurationWeight p S * f S * g S) =
      ∫ S, f S * g S ∂p.toMeasure := by
    calc
      (∑ S, configurationWeight p S * f S * g S) =
          ∑ S, configurationWeight p S * (f S * g S) :=
        Finset.sum_congr rfl fun S _ => by ring
      _ = ∫ S, f S * g S ∂p.toMeasure := hInt (fun S => f S * g S)
  unfold weightCov weightMass
  rw [sum_configurationWeight, hfg, hInt f, hInt g, one_mul]

/-- **Feder--Mihail negative association at the integrated PMF definition.**
The hypotheses are exactly those of `WeightFederMihailClass`: nonnegative
fixed-rank weights, closure under both coordinate pinnings, and negative
covariance of each coordinate with all increasing functionals on the others. -/
theorem negativeAssociation_of_weightFederMihailClass
    {d : ℕ} (C : WeightFederMihailClass ι d)
    {mι : MeasurableSpace (Finset ι)} [MeasurableSingletonClass (Finset ι)]
    {p : PMF (Finset ι)} (hp : C.mem (configurationWeight p)) :
    NegativeAssociation p := by
  intro A B hdisj f g hf_dep hg_dep _ _ hf_inc hg_inc
  have hf_weight : WeightDependsOn A f := weightDependsOn_of_integrated hf_dep
  have hg_weight : WeightDependsOn B g := weightDependsOn_of_integrated hg_dep
  have hcov := weightFederMihail_full_na C A.card A B rfl hdisj
    (configurationWeight p) hp f g hf_inc hf_weight hg_inc hg_weight
  rw [weightCov_configurationWeight] at hcov
  linarith

/-- A packaged version that avoids explicitly constructing the class. -/
theorem negativeAssociation_of_weightClass_data {d : ℕ}
    (P : (Finset ι → ℝ) → Prop)
    (hnn : ∀ μ, P μ → ∀ S, 0 ≤ μ S)
    (hrank : ∀ μ, P μ → WeightFixedRank d μ)
    (hzero : ∀ μ, P μ → ∀ e, P (weightCondZero e μ))
    (hone : ∀ μ, P μ → ∀ e, P (weightCondOne e μ))
    (hcna1 : ∀ μ, P μ → WeightCNA1 μ)
    {mι : MeasurableSpace (Finset ι)} [MeasurableSingletonClass (Finset ι)]
    {p : PMF (Finset ι)} (hp : P (configurationWeight p)) :
    NegativeAssociation p := by
  let C : WeightFederMihailClass ι d := {
    mem := P
    nonneg := hnn
    fixedRank := hrank
    closed_zero := hzero
    closed_one := hone
    cna1 := hcna1
  }
  exact negativeAssociation_of_weightFederMihailClass C hp

end LargestTypicalDegrees.Concentration.Phase16
