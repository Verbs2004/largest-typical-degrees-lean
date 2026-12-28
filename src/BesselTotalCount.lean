/-
Total-count stability and Chernoff bounds for restrictions and for the actual
finite-window BOO Bessel determinantal law.

This is a finite-window result only. It does not assert the still-open
Poissonized Plancherel/Maya identification.
-/
import RankDecomposition
import BesselWindowLaw

open scoped BigOperators Matrix MatrixOrder ENNReal ComplexConjugate
open Finset Filter MeasureTheory ProbabilityTheory Polynomial

namespace LargestTypicalDegrees.Concentration.Phase6

open LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Strong-Rayleigh stability is inherited by the actual restriction of a
configuration law to any finite site window. -/
theorem strongRayleighRealPolynomial_restrictToWindow
    {p : PMF (Finset ι)} {K : Matrix ι ι ℝ} (hgen : HasProjectionGenerating p K)
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef) (I : Finset ι) :
    StrongRayleighRealPolynomial
      (configurationPolynomial (p.map (restrictToWindow I))) := by
  have hc := contraction_submatrix K hK hK1 I
  exact strongRayleighRealPolynomial_configuration_of_contraction
    (hasProjectionGenerating_restrictToWindow hgen I) hc.1 hc.2

/-- Diagonal real-rootedness for the count in an arbitrary window of a
determinantal contraction law. -/
theorem noUpperHalfPlaneRoots_totalCountPolynomial_restrictToWindow
    {p : PMF (Finset ι)} {K : Matrix ι ι ℝ} (hgen : HasProjectionGenerating p K)
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef) (I : Finset ι) :
    NoUpperHalfPlaneRoots (totalCountPolynomial (p.map (restrictToWindow I))) :=
  noUpperHalfPlaneRoots_totalCountPolynomial
    (strongRayleighRealPolynomial_restrictToWindow hgen hK hK1 I)

/-- The mean number of points in a window is the trace of the compressed
kernel. -/
theorem totalCountMean_restrictToWindow_eq_trace
    {p : PMF (Finset ι)} {K : Matrix ι ι ℝ} (hgen : HasProjectionGenerating p K)
    (I : Finset ι) :
    totalCountMean (p.map (restrictToWindow I)) =
      (K.submatrix ((↑) : I → ι) ((↑) : I → ι)).trace :=
  totalCountMean_eq_trace (hasProjectionGenerating_restrictToWindow hgen I)

/-- Upper Chernoff bound for the number of points in an arbitrary window. -/
theorem measureReal_totalCountPMF_restrictToWindow_ge_le_exp
    {p : PMF (Finset ι)} {K : Matrix ι ι ℝ} (hgen : HasProjectionGenerating p K)
    (hK : K.PosSemidef) (hK1 : (1 - K).PosSemidef) (I : Finset ι)
    [MeasurableSpace (Finset I)] [MeasurableSingletonClass (Finset I)]
    {u : ℝ} (hu : 0 ≤ u) (ε : ℝ) :
    (totalCountPMF (p.map (restrictToWindow I))).toMeasure.real
      {n | ε ≤ (n : ℝ) - totalCountMean (p.map (restrictToWindow I))} ≤
      Real.exp (totalCountMean (p.map (restrictToWindow I)) *
        (Real.exp u - 1 - u) - u * ε) :=
  measureReal_totalCountPMF_ge_le_exp
    (strongRayleighRealPolynomial_restrictToWindow hgen hK hK1 I) hu ε

section Bessel

open LargestTypicalDegrees

/-- Strong-Rayleigh stability of the actual finite-window BOO Bessel law. -/
theorem strongRayleighRealPolynomial_besselWindow (I : Finset ℤ) (x : ℝ) :
    StrongRayleighRealPolynomial (configurationPolynomial (besselWindowPMF I x)) :=
  strongRayleighRealPolynomial_contractionPMF _
    (besselWindowKernel_posSemidef I x) (one_sub_besselWindowKernel_posSemidef I x)

/-- The total-count generating polynomial of every actual BOO finite-window law
is real rooted. -/
theorem noUpperHalfPlaneRoots_totalCountPolynomial_besselWindow
    (I : Finset ℤ) (x : ℝ) :
    NoUpperHalfPlaneRoots (totalCountPolynomial (besselWindowPMF I x)) :=
  noUpperHalfPlaneRoots_totalCountPolynomial
    (strongRayleighRealPolynomial_besselWindow I x)

/-- The actual BOO finite-window count mean is the trace of its Bessel kernel. -/
theorem totalCountMean_besselWindow_eq_trace (I : Finset ℤ) (x : ℝ) :
    totalCountMean (besselWindowPMF I x) = (besselWindowKernel I x).trace :=
  totalCountMean_contraction_eq_trace _
    (besselWindowKernel_posSemidef I x) (one_sub_besselWindowKernel_posSemidef I x)

/-- Actual BOO finite-window upper Chernoff bound, with the trace as the mean
parameter. -/
theorem measureReal_totalCountPMF_besselWindow_ge_le_exp
    (I : Finset ℤ) (x : ℝ) [MeasurableSpace (Finset I)]
    [MeasurableSingletonClass (Finset I)] {u : ℝ} (hu : 0 ≤ u) (ε : ℝ) :
    (totalCountPMF (besselWindowPMF I x)).toMeasure.real
      {n | ε ≤ (n : ℝ) - (besselWindowKernel I x).trace} ≤
      Real.exp ((besselWindowKernel I x).trace * (Real.exp u - 1 - u) - u * ε) := by
  have h := measureReal_totalCountPMF_ge_le_exp
    (strongRayleighRealPolynomial_besselWindow I x) hu ε
  rw [totalCountMean_besselWindow_eq_trace] at h
  exact h

/-- Actual BOO finite-window two-sided Chernoff bound, with the trace as the
mean parameter. -/
theorem measureReal_abs_totalCountPMF_besselWindow_le_exp
    (I : Finset ℤ) (x : ℝ) [MeasurableSpace (Finset I)]
    [MeasurableSingletonClass (Finset I)] {u : ℝ} (hu : 0 ≤ u)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (totalCountPMF (besselWindowPMF I x)).toMeasure.real
      {n | ε ≤ |(n : ℝ) - (besselWindowKernel I x).trace|} ≤
      Real.exp ((besselWindowKernel I x).trace * (Real.exp u - 1 - u) - u * ε) +
      Real.exp ((besselWindowKernel I x).trace * (Real.exp (-u) - 1 + u) - u * ε) := by
  have h := measureReal_abs_totalCountPMF_le_exp
    (strongRayleighRealPolynomial_besselWindow I x) hu hε
  rw [totalCountMean_besselWindow_eq_trace] at h
  exact h

/-- The actual BOO count law has the explicit spectral Bernoulli/rank
mixture decomposition. -/
theorem totalCountPMF_besselWindow_rankDecomposition (I : Finset ℤ) (x : ℝ) :
    totalCountPMF (besselWindowPMF I x) =
      (bernoulliSubsetPMF (besselWindowKernel_posSemidef I x).isHermitian.eigenvalues
        (besselWindowKernel_posSemidef I x).eigenvalues_nonneg
        (eigenvalues_le_one_of_one_sub_posSemidef
          (besselWindowKernel_posSemidef I x)
          (one_sub_besselWindowKernel_posSemidef I x))).bind
            (fun T => PMF.pure T.card) :=
  totalCountPMF_contraction _
    (besselWindowKernel_posSemidef I x) (one_sub_besselWindowKernel_posSemidef I x)

end Bessel

end LargestTypicalDegrees.Concentration.Phase6
