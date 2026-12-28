/-
Explicit Poisson-binomial realization of a strong-Rayleigh total-count law.

Real roots are retained with multiplicity by indexing the independent
Bernoulli coordinates with the root list's finite positions. The conclusion is
an equality of PMFs on `ℕ`, not merely an MGF inequality.
-/
import TotalCountPushforward

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase6

open LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Independent Boolean coordinates indexed by parameters in `[0,1]`. -/
noncomputable def independentBernoulliConfigurationPMF
    (q : ι → Set.Icc (0 : ℝ) 1) : PMF (Finset ι) :=
  bernoulliSubsetPMF (fun i => (q i : ℝ))
    (fun i => (q i).property.1) (fun i => (q i).property.2)

/-- The sum of the independent Boolean coordinates, as a PMF on `ℕ`. -/
noncomputable def independentBernoulliCountPMF
    (q : ι → Set.Icc (0 : ℝ) 1) : PMF ℕ :=
  totalCountPMF (independentBernoulliConfigurationPMF q)

/-- Probability generating function of an independent-Bernoulli subset law. -/
lemma eval_totalCountPolynomial_independentBernoulliConfiguration
    (q : ι → Set.Icc (0 : ℝ) 1) (x : ℝ) :
    (totalCountPolynomial (independentBernoulliConfigurationPMF q)).eval x =
      ∏ i : ι, (1 - (q i : ℝ) + (q i : ℝ) * x) := by
  classical
  rw [eval_totalCountPolynomial]
  let r : ι → ℝ := fun i => (q i : ℝ)
  have hr0 : ∀ i, 0 ≤ r i := fun i => (q i).property.1
  have hr1 : ∀ i, r i ≤ 1 := fun i => (q i).property.2
  calc
    configurationGenerating (independentBernoulliConfigurationPMF q) (fun _ => x) =
        ∑ T : Finset ι, bernoulliSubsetWeight r T * x ^ T.card := by
      unfold configurationGenerating configurationWeight
        independentBernoulliConfigurationPMF
      apply Finset.sum_congr rfl
      intro T hT
      rw [bernoulliSubsetPMF_apply]
      simp only [Finset.prod_const]
      have hnonneg : 0 ≤ bernoulliSubsetWeight (fun i => (q i : ℝ)) T :=
        bernoulliSubsetWeight_nonneg hr0 hr1 T
      rw [ENNReal.toReal_ofReal hnonneg]
    _ = ∑ T : Finset ι, subsetWeight (fun i => r i * x) (fun i => 1 - r i) T := by
      apply Finset.sum_congr rfl
      intro T hT
      unfold bernoulliSubsetWeight subsetWeight
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      ring
    _ = ∏ i : ι, (r i * x + (1 - r i)) := sum_subsetWeight _ _
    _ = ∏ i : ι, (1 - (q i : ℝ) + (q i : ℝ) * x) := by
      apply Finset.prod_congr rfl
      intro i hi
      dsimp [r]
      ring

/-- Bernoulli parameters attached to the roots of a stable total-count
polynomial, with one coordinate per root occurrence. -/
noncomputable def rootBernoulliParameters {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p)) :
    Fin (totalCountPolynomial p).roots.toList.length → Set.Icc (0 : ℝ) 1 :=
  fun i =>
    let r := (totalCountPolynomial p).roots.toList.get i
    ⟨bernoulliParam r, bernoulliParam_mem_unitInterval
      (nonpos_of_mem_roots (totalCountPolynomial_ne_zero p)
        (coeff_totalCountPolynomial_nonneg p)
        (noUpperHalfPlaneRoots_totalCountPolynomial hSR)
        (Multiset.mem_toList.mp (List.get_mem _ i)))⟩

/-- Independent-Bernoulli configuration law associated to all roots of the
strong-Rayleigh total-count polynomial. -/
noncomputable def rootBernoulliConfigurationPMF {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p)) : PMF (Finset
      (Fin (totalCountPolynomial p).roots.toList.length)) :=
  independentBernoulliConfigurationPMF (rootBernoulliParameters hSR)

/-- Explicit Poisson-binomial realization of the strong-Rayleigh count law. -/
noncomputable def rootBernoulliCountPMF {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p)) : PMF ℕ :=
  independentBernoulliCountPMF (rootBernoulliParameters hSR)

/-- The independent root factors have exactly the original total-count
probability generating polynomial. -/
theorem totalCountPolynomial_rootBernoulliConfiguration {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p)) :
    totalCountPolynomial (rootBernoulliConfigurationPMF hSR) = totalCountPolynomial p := by
  classical
  apply Polynomial.funext
  intro x
  unfold rootBernoulliConfigurationPMF
  rw [eval_totalCountPolynomial_independentBernoulliConfiguration,
    eval_eq_prod_bernoulli_of_noUpperHalfPlaneRoots (totalCountPolynomial_ne_zero p)
      (coeff_totalCountPolynomial_nonneg p)
      (noUpperHalfPlaneRoots_totalCountPolynomial hSR)
      (eval_one_totalCountPolynomial p)]
  unfold rootBernoulliParameters
  simpa only [List.get_eq_getElem] using
    (Fin.prod_univ_fun_getElem (totalCountPolynomial p).roots.toList
      (fun r : ℝ => 1 - bernoulliParam r + bernoulliParam r * x)).trans
      (Multiset.prod_map_toList (totalCountPolynomial p).roots
        (fun r : ℝ => 1 - bernoulliParam r + bernoulliParam r * x))

/-- **Poisson-binomial identity of PMFs.** The total-count law of every
strong-Rayleigh finite configuration measure is exactly the sum of the
independent Bernoulli coordinates attached to its roots. -/
theorem rootBernoulliCountPMF_eq_totalCountPMF {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p)) :
    rootBernoulliCountPMF hSR = totalCountPMF p := by
  apply PMF.ext
  intro n
  apply (ENNReal.toReal_eq_toReal_iff'
    ((rootBernoulliCountPMF hSR).apply_ne_top n)
    ((totalCountPMF p).apply_ne_top n)).mp
  change (totalCountPMF (rootBernoulliConfigurationPMF hSR) n).toReal =
    (totalCountPMF p n).toReal
  rw [totalCountPMF_toReal_apply, totalCountPMF_toReal_apply,
    totalCountPolynomial_rootBernoulliConfiguration]

end LargestTypicalDegrees.Concentration.Phase6
