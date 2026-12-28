/-
The Bessel vacuum-defect window has the BOO correlation generating kernel.

Complementation changes the Bessel particle law to the vacuum-defect law.  A
diagonal involution then identifies its kernel with BOO's signed correlation
kernel, including all diagonal and mixed-sign entries.
-/
import DeterminantalDefectGenerating
import BooSquareSummability

noncomputable section

open scoped BigOperators Matrix ENNReal Nat NNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees

open Concentration PlancherelMaya

/-- BOO's signed correlation kernel as an infinite integer matrix. -/
noncomputable def booCorrelationSiteMatrix (t : ℝ) : Matrix ℤ ℤ ℝ :=
  booCorrelationSite t

/-- Its compression to a finite integer window. -/
noncomputable def booCorrelationWindowKernel (I : Finset ℤ) (t : ℝ) : Matrix I I ℝ :=
  (booCorrelationSiteMatrix t).submatrix Subtype.val Subtype.val

lemma booCorrelationWindowKernel_eq_gauge_besselDefect
    (I : Finset ℤ) (t : ℝ) :
    booCorrelationWindowKernel I t =
      pointwiseGauge (besselDefectKernel I (2 * t)) (fun i => booEpsilon i.1) := by
  ext i j
  change booCorrelationSite t i.1 j.1 = booEpsilon i.1 *
    (if i ∈ vacuumWindow I then (1 - besselWindowKernel I (2 * t)) i j
      else besselWindowKernel I (2 * t) i j) * booEpsilon j.1
  by_cases hij : i = j
  · subst j
    by_cases hi : 0 ≤ i.1
    · have hiN : ¬ i.1 < 0 := not_lt_of_ge hi
      simp only [booCorrelationSite, hi, if_pos, one_mul,
        Finset.mem_filter, Finset.mem_univ, true_and, hiN,
        vacuumWindow, besselWindowKernel, besselProjectionX_eq, if_false]
      have hei := booEpsilon_sq i.1
      calc
        besselProjection i.1 i.1 t = besselProjection i.1 i.1 t * booEpsilon i.1 ^ 2 := by
          rw [hei, mul_one]
        _ = _ := by ring
    · have hiN : i.1 < 0 := lt_of_not_ge hi
      simp only [booCorrelationSite, hi, if_false, hiN, if_pos,
        Finset.mem_filter, Finset.mem_univ, true_and, Matrix.sub_apply,
        vacuumWindow, Matrix.one_apply, besselWindowKernel, besselProjectionX_eq]
      have hei := booEpsilon_sq i.1
      calc
        1 - besselProjection i.1 i.1 t =
            (1 - besselProjection i.1 i.1 t) * booEpsilon i.1 ^ 2 := by rw [hei, mul_one]
        _ = _ := by ring
  · have hv : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    by_cases hi : 0 ≤ i.1
    · have hiN : ¬ i.1 < 0 := not_lt_of_ge hi
      simp only [booCorrelationSite, hv, if_false, hi, if_pos, one_mul,
        Finset.mem_filter, Finset.mem_univ, true_and, hiN,
        vacuumWindow, besselWindowKernel, besselProjectionX_eq]
      ring
    · have hiN : i.1 < 0 := lt_of_not_ge hi
      simp only [booCorrelationSite, if_false, hi, hiN, if_pos,
        Finset.mem_filter, Finset.mem_univ, true_and, Matrix.sub_apply,
        vacuumWindow, Matrix.one_apply, hv, hij, besselWindowKernel, besselProjectionX_eq]
      ring

/-- **The actual Bessel vacuum-defect law has BOO's signed generating
kernel.**  This is a finite-dimensional statement and does not identify that
law with Poissonized Plancherel measure. -/
theorem hasProjectionGenerating_besselDefect_booCorrelation
    (I : Finset ℤ) (t : ℝ) :
    HasProjectionGenerating (besselDefectWindowPMF I (2 * t))
      (booCorrelationWindowKernel I t) := by
  rw [booCorrelationWindowKernel_eq_gauge_besselDefect]
  apply hasProjectionGenerating_pointwiseGauge
    (hasProjectionGenerating_flipConfiguration (besselWindowPMF I (2 * t))
      (besselWindowKernel I (2 * t)) (hasProjectionGenerating_besselWindow I (2 * t))
      (vacuumWindow I))
  intro i
  have h := booEpsilon_sq i.1
  nlinarith

end LargestTypicalDegrees
