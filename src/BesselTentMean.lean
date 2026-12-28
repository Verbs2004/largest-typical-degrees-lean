/-
The complete non-correlation tent sum as a Bessel pair integral.
-/
import BesselMeanProfileLag

open scoped BigOperators Topology Nat Real
open Filter MeasureTheory Set

namespace LargestTypicalDegrees

open RandomizedRounding

/-- Integrability of the explicit main part of the tent expansion. -/
lemma integrable_tentReferenceMain_besselPair (t : ℝ) :
    Integrable (fun z : ℤ × ℤ => tentReferenceMain (diffSize z.1 z.2))
      (besselPairMeasure t) := by
  have hlog := integrable_logSecond_besselPairDifference t
  have h2 := integrable_besselPairDifference_pow 2 t
  have habs := integrable_besselPairDifference_abs_pow 1 t
  have hfun : (fun z : ℤ × ℤ => tentReferenceMain (diffSize z.1 z.2)) =
      (fun z => (1 / 2 : ℝ) * logSecond ((besselPairDifference z : ℤ) : ℝ) -
        (3 / 4 : ℝ) * ((besselPairDifference z : ℤ) : ℝ) ^ 2 +
        Real.log (2 * Real.pi) / 2 * |((besselPairDifference z : ℤ) : ℝ)|) := by
    funext z
    have hcast : ((diffSize z.1 z.2 : ℕ) : ℝ) =
        |((besselPairDifference z : ℤ) : ℝ)| := by
      simp [diffSize, besselPairDifference, Int.cast_abs]
    unfold tentReferenceMain
    rw [hcast, sq_abs]
    unfold logSecond
    ring
  rw [hfun]
  exact ((hlog.const_mul (1 / 2 : ℝ)).sub (h2.const_mul (3 / 4 : ℝ))).add
    (by simpa only [pow_one] using habs.const_mul (Real.log (2 * Real.pi) / 2))

lemma integrable_tentExpansion_besselPair {t : ℝ} (ht : 1 ≤ t) :
    Integrable (fun z : ℤ × ℤ => tentReferenceMain (diffSize z.1 z.2) +
      tentError (diffSize z.1 z.2)) (besselPairMeasure t) :=
  (integrable_tentReferenceMain_besselPair t).add (integrable_tentError_besselPair ht)

/-- Pointwise finite-support evaluation of the positive-lag tent series. -/
theorem hasSum_lag_intPos_tent (z : ℤ × ℤ) :
    HasSum (fun h : ℕ => Real.log ((h + 1 : ℕ) : ℝ) *
      intPos (|z.1 - z.2| - ((h + 1 : ℕ) : ℤ)))
      (tentReferenceMain (diffSize z.1 z.2) + tentError (diffSize z.1 z.2)) := by
  let d : ℕ := diffSize z.1 z.2
  have hcast : |z.1 - z.2| = (d : ℤ) := Int.abs_eq_natAbs _
  simp_rw [hcast]
  have hzero : ∀ h ∉ Finset.range d,
      Real.log ((h + 1 : ℕ) : ℝ) * intPos ((d : ℤ) - ((h + 1 : ℕ) : ℤ)) = 0 := by
    intro h hh
    have hdh : d ≤ h := by simpa only [Finset.mem_range, not_lt] using hh
    have hnonpos : (d : ℤ) - ((h + 1 : ℕ) : ℤ) ≤ 0 := by
      push_cast
      omega
    rw [intPos_of_nonpos hnonpos, mul_zero]
  have hs : HasSum (fun h : ℕ => Real.log ((h + 1 : ℕ) : ℝ) *
      intPos ((d : ℤ) - ((h + 1 : ℕ) : ℤ)))
      (∑ h ∈ Finset.range d, Real.log ((h + 1 : ℕ) : ℝ) *
        intPos ((d : ℤ) - ((h + 1 : ℕ) : ℤ))) :=
    hasSum_sum_of_ne_finset_zero hzero
  have hreindex :
      (∑ h ∈ Finset.range d, Real.log ((h + 1 : ℕ) : ℝ) *
        intPos ((d : ℤ) - ((h + 1 : ℕ) : ℤ))) =
      ∑ h ∈ Finset.Icc (1 : ℤ) (d : ℤ),
        Real.log (h : ℝ) * intPos ((d : ℤ) - h) := by
    apply Finset.sum_bij (fun h _ => ((h + 1 : ℕ) : ℤ))
    · intro h hh
      simp only [Finset.mem_range] at hh
      simp only [Finset.mem_Icc]
      omega
    · intro a ha b hb hab
      have heq : a + 1 = b + 1 := by exact_mod_cast hab
      omega
    · intro h hh
      simp only [Finset.mem_Icc] at hh
      have hnonneg : 0 ≤ h := by omega
      have hc : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hnonneg
      refine ⟨h.toNat - 1, ?_, ?_⟩
      · simp only [Finset.mem_range]
        omega
      · push_cast
        omega
    · intro h hh
      push_cast
      rfl
  rw [hreindex] at hs
  have htent := sum_lag_intPos_eq_tent (N := d) (d := d) le_rfl
  rw [htent] at hs
  unfold tentError
  convert hs using 1 <;> ring

/-- The lagged positive-part integrals sum to the tent integral. -/
theorem hasSum_integral_lag_intPos_tent {t : ℝ} (ht : 1 ≤ t) :
    HasSum (fun h : ℕ => ∫ z : ℤ × ℤ, Real.log ((h + 1 : ℕ) : ℝ) *
      intPos (|z.1 - z.2| - ((h + 1 : ℕ) : ℤ)) ∂besselPairMeasure t)
      (∫ z : ℤ × ℤ, (tentReferenceMain (diffSize z.1 z.2) +
        tentError (diffSize z.1 z.2)) ∂besselPairMeasure t) := by
  let F : ℕ → (ℤ × ℤ) → ℝ := fun h z => Real.log ((h + 1 : ℕ) : ℝ) *
    intPos (|z.1 - z.2| - ((h + 1 : ℕ) : ℤ))
  change HasSum (fun h => ∫ z, F h z ∂besselPairMeasure t) _
  have hF0 (h : ℕ) (z : ℤ × ℤ) : 0 ≤ F h z := by
    dsimp [F]
    exact mul_nonneg (Real.log_natCast_nonneg _) (by
      rw [intPos_eq_max]
      exact le_max_right _ _)
  apply hasSum_integral_of_dominated_convergence F
  · intro h
    exact Measurable.of_discrete.aestronglyMeasurable
  · intro h
    filter_upwards [] with z
    exact Real.norm_of_nonneg (hF0 h z) |>.le
  · filter_upwards [] with z
    exact (hasSum_lag_intPos_tent z).summable
  · have heq : (fun z : ℤ × ℤ => ∑' h, F h z) =
        (fun z => tentReferenceMain (diffSize z.1 z.2) +
          tentError (diffSize z.1 z.2)) := by
      funext z
      exact (hasSum_lag_intPos_tent z).tsum_eq
    rw [heq]
    exact integrable_tentExpansion_besselPair ht
  · filter_upwards [] with z
    exact hasSum_lag_intPos_tent z

/-- The full lag-weighted mean-profile sum is the non-correlation tent
integral.  Nonnegative dominated convergence justifies the interchange. -/
theorem two_tsum_log_mul_besselMeanProfile_lag {t : ℝ} (ht : 1 ≤ t) :
    2 * (∑' h : ℕ, Real.log ((h + 1 : ℕ) : ℝ) *
      (∑' j : ℤ, besselMeanProfile t (j + ((h + 1 : ℕ) : ℤ)) *
        (1 - besselMeanProfile t j))) =
    ∫ z : ℤ × ℤ, (tentReferenceMain (diffSize z.1 z.2) +
      tentError (diffSize z.1 z.2)) ∂besselPairMeasure t := by
  let F : ℕ → (ℤ × ℤ) → ℝ := fun h z => Real.log ((h + 1 : ℕ) : ℝ) *
    intPos (|z.1 - z.2| - ((h + 1 : ℕ) : ℤ))
  have hF0 (h : ℕ) (z : ℤ × ℤ) : 0 ≤ F h z := by
    dsimp [F]
    exact mul_nonneg (Real.log_natCast_nonneg _) (by
      rw [intPos_eq_max]
      exact le_max_right _ _)
  have hFint (h : ℕ) : Integrable (F h) (besselPairMeasure t) :=
    (integrable_intPos_abs_besselPair t (h + 1)).const_mul _
  have hsum : HasSum (fun h => ∫ z, F h z ∂besselPairMeasure t)
      (∫ z : ℤ × ℤ, (tentReferenceMain (diffSize z.1 z.2) +
        tentError (diffSize z.1 z.2)) ∂besselPairMeasure t) := by
    simpa only [F] using hasSum_integral_lag_intPos_tent ht
  have hsum' := hsum.tsum_eq
  calc
    2 * (∑' h : ℕ, Real.log ((h + 1 : ℕ) : ℝ) *
      (∑' j : ℤ, besselMeanProfile t (j + ((h + 1 : ℕ) : ℤ)) *
        (1 - besselMeanProfile t j))) =
        ∑' h : ℕ, ∫ z, F h z ∂besselPairMeasure t := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro h
      rw [tsum_besselMeanProfile_lag_integral]
      dsimp [F]
      rw [integral_const_mul]
      ring
    _ = _ := hsum'

/-- Summability of the logarithmically weighted mean-profile lag terms. -/
theorem summable_log_mul_besselMeanProfile_lag {t : ℝ} (ht : 1 ≤ t) :
    Summable (fun h : ℕ => Real.log ((h + 1 : ℕ) : ℝ) *
      (∑' j : ℤ, besselMeanProfile t (j + ((h + 1 : ℕ) : ℤ)) *
        (1 - besselMeanProfile t j))) := by
  have hs := hasSum_integral_lag_intPos_tent ht
  have hs2 : HasSum (fun h : ℕ => 2 * (Real.log ((h + 1 : ℕ) : ℝ) *
      (∑' j : ℤ, besselMeanProfile t (j + ((h + 1 : ℕ) : ℤ)) *
        (1 - besselMeanProfile t j))))
      (∫ z : ℤ × ℤ, (tentReferenceMain (diffSize z.1 z.2) +
        tentError (diffSize z.1 z.2)) ∂besselPairMeasure t) := by
    apply hs.congr_fun
    intro h
    rw [tsum_besselMeanProfile_lag_integral, integral_const_mul]
    ring
  have hhalf := hs2.summable.mul_left (1 / 2 : ℝ)
  apply hhalf.congr
  intro h
  ring

end LargestTypicalDegrees
