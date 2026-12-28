/-
Diagonal total-count polynomials and their actual pushforward PMFs.

The diagonal of a strong-Rayleigh configuration polynomial is real rooted.
This module constructs the cardinality law, proves its probability generating
function and mean formulas, and connects it to the Phase-5 Bernoulli/Poissonian
majorant. Probability-tail consequences are proved in `TotalCountChernoff`.
-/
import ContractionStability
import RealRootedPolynomial

open scoped BigOperators Matrix ENNReal ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase6

open LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ordinary univariate probability generating polynomial of the number of
occupied sites. -/
noncomputable def totalCountPolynomial (p : PMF (Finset ι)) : ℝ[X] :=
  ∑ s : Finset ι, Polynomial.C (configurationWeight p s) * Polynomial.X ^ s.card

/-- The actual pushforward probability mass function of the total count. -/
noncomputable def totalCountPMF (p : PMF (Finset ι)) : PMF ℕ :=
  p.map (fun s => s.card)

@[simp] lemma eval_totalCountPolynomial (p : PMF (Finset ι)) (x : ℝ) :
    (totalCountPolynomial p).eval x = configurationGenerating p (fun _ => x) := by
  unfold totalCountPolynomial configurationGenerating
  change (Polynomial.evalRingHom x) (∑ s : Finset ι, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp

lemma configurationWeight_nonneg (p : PMF (Finset ι)) (s : Finset ι) :
    0 ≤ configurationWeight p s := ENNReal.toReal_nonneg

lemma sum_configurationWeight (p : PMF (Finset ι)) :
    ∑ s : Finset ι, configurationWeight p s = 1 := by
  unfold configurationWeight
  calc
    (∑ s : Finset ι, (p s).toReal) = (∑ s : Finset ι, p s).toReal :=
      (ENNReal.toReal_sum (fun s _ => p.apply_ne_top s)).symm
    _ = (∑' s : Finset ι, p s).toReal := by rw [tsum_fintype]
    _ = 1 := by rw [p.tsum_coe]; exact ENNReal.toReal_one

@[simp] lemma eval_one_totalCountPolynomial (p : PMF (Finset ι)) :
    (totalCountPolynomial p).eval 1 = 1 := by
  rw [eval_totalCountPolynomial]
  simpa [configurationGenerating] using sum_configurationWeight p

lemma coeff_totalCountPolynomial (p : PMF (Finset ι)) (n : ℕ) :
    (totalCountPolynomial p).coeff n =
      ∑ s : Finset ι, if n = s.card then configurationWeight p s else 0 := by
  simp [totalCountPolynomial, Polynomial.coeff_C_mul_X_pow]

lemma coeff_totalCountPolynomial_nonneg (p : PMF (Finset ι)) (n : ℕ) :
    0 ≤ (totalCountPolynomial p).coeff n := by
  rw [coeff_totalCountPolynomial]
  apply Finset.sum_nonneg
  intro s hs
  split_ifs
  · exact configurationWeight_nonneg p s
  · exact le_rfl

lemma totalCountPolynomial_ne_zero (p : PMF (Finset ι)) :
    totalCountPolynomial p ≠ 0 := by
  intro hzero
  have h := eval_one_totalCountPolynomial p
  rw [hzero] at h
  norm_num at h

@[simp] lemma eval₂_totalCountPolynomial (p : PMF (Finset ι)) (z : ℂ) :
    Polynomial.eval₂ Complex.ofRealHom z (totalCountPolynomial p) =
      MvPolynomial.eval₂ Complex.ofRealHom (fun _ => z) (configurationPolynomial p) := by
  unfold totalCountPolynomial configurationPolynomial
  change (Polynomial.eval₂RingHom Complex.ofRealHom z) (∑ s : Finset ι, _) = _
  rw [map_sum, MvPolynomial.eval₂_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp

/-- Diagonalization of a strong-Rayleigh real polynomial excludes roots in the
open upper half-plane. -/
theorem noUpperHalfPlaneRoots_totalCountPolynomial {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p)) :
    NoUpperHalfPlaneRoots (totalCountPolynomial p) := by
  intro z hz
  have halg : (algebraMap ℝ ℂ) = Complex.ofRealHom := by ext x; simp
  rw [Polynomial.aeval_def, halg, eval₂_totalCountPolynomial]
  exact hSR (fun _ => z) (fun _ => hz)

/-- The diagonal total-count polynomial of a finite real symmetric contraction
is real rooted. -/
theorem noUpperHalfPlaneRoots_totalCountPolynomial_contraction
    {p : PMF (Finset ι)} {K : Matrix ι ι ℝ} (hgen : HasProjectionGenerating p K)
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef) :
    NoUpperHalfPlaneRoots (totalCountPolynomial p) :=
  noUpperHalfPlaneRoots_totalCountPolynomial
    (strongRayleighRealPolynomial_configuration_of_contraction hgen hK hK1)

/-- Bernoulli-factor MGF majorant for the cardinality law of a strong-Rayleigh
configuration measure. -/
theorem eval_exp_le_exp_poissonMean_totalCount {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p)) (u : ℝ) :
    (totalCountPolynomial p).eval (Real.exp u) ≤
      Real.exp (poissonMean (totalCountPolynomial p) * (Real.exp u - 1)) :=
  eval_exp_le_exp_poissonMean (totalCountPolynomial_ne_zero p)
    (coeff_totalCountPolynomial_nonneg p)
    (noUpperHalfPlaneRoots_totalCountPolynomial hSR)
    (eval_one_totalCountPolynomial p) u

/-- Centered form of the total-count Poissonian majorant. -/
theorem eval_exp_mul_exp_neg_mul_poissonMean_totalCount {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p)) (u : ℝ) :
    (totalCountPolynomial p).eval (Real.exp u) *
        Real.exp (-u * poissonMean (totalCountPolynomial p)) ≤
      Real.exp (poissonMean (totalCountPolynomial p) * (Real.exp u - 1 - u)) :=
  eval_exp_mul_exp_neg_mul_poissonMean_le (totalCountPolynomial_ne_zero p)
    (coeff_totalCountPolynomial_nonneg p)
    (noUpperHalfPlaneRoots_totalCountPolynomial hSR)
    (eval_one_totalCountPolynomial p) u

/-- The derivative of the total-count generating polynomial is the weighted
sum of configuration cardinalities. -/
@[simp] lemma derivative_eval_one_totalCountPolynomial (p : PMF (Finset ι)) :
    (totalCountPolynomial p).derivative.eval 1 =
      ∑ s : Finset ι, configurationWeight p s * s.card := by
  unfold totalCountPolynomial
  rw [Polynomial.derivative_sum]
  change (Polynomial.evalRingHom 1) (∑ s : Finset ι, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]

/-- The total-count mean, written directly as an expectation on configurations. -/
noncomputable def totalCountMean (p : PMF (Finset ι)) : ℝ :=
  ∑ s : Finset ι, configurationWeight p s * s.card

@[simp] lemma derivative_eval_one_eq_totalCountMean (p : PMF (Finset ι)) :
    (totalCountPolynomial p).derivative.eval 1 = totalCountMean p := by
  rw [derivative_eval_one_totalCountPolynomial]
  rfl

/-- The Bernoulli-factor mean parameter is the actual total-count mean. -/
theorem poissonMean_totalCount_eq_mean {p : PMF (Finset ι)}
    (hSR : StrongRayleighRealPolynomial (configurationPolynomial p)) :
    poissonMean (totalCountPolynomial p) = totalCountMean p := by
  rw [← derivative_eval_one_eq_totalCountMean]
  exact (derivative_eval_one_eq_poissonMean (totalCountPolynomial_ne_zero p)
    (coeff_totalCountPolynomial_nonneg p)
    (noUpperHalfPlaneRoots_totalCountPolynomial hSR)
    (eval_one_totalCountPolynomial p)).symm

end LargestTypicalDegrees.Concentration.Phase6
