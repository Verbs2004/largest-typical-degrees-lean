/- The uniform first-variation estimate for randomized arcsine rounding. -/
import FirstVariationTerms
import NearFieldSummation

open scoped BigOperators Topology Real
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- Uniform far-field constant, independent of the angle and finite index set. -/
noncomputable def farFirstVariationBound : ℝ := 32 * ∑' n : ℤ, intCauchy n

/-- Uniform rounded near-field constant. -/
noncomputable def roundedNearFirstVariationBound : ℝ := 5 * Real.log 3

/-- Uniform logarithmic near-field constant at scale `t`. -/
noncomputable def densityNearFirstVariationBound (t : ℝ) : ℝ :=
  (1 / Real.pi) * (bulkNearFieldBound t + 12 * endpointNearFieldBound t)

/-- The three explicit constants together. -/
noncomputable def firstVariationBound (t : ℝ) : ℝ :=
  farFirstVariationBound + roundedNearFirstVariationBound + densityNearFirstVariationBound t

theorem angleAverage_fullRoundingError_eq {t : ℝ} (ht : 0 < t) (i : ℤ) :
    angleAverage (fullRoundingError t i) =
      angleAverage (roundedPotentialTerm t i) -
        (Real.log t + arcsinePotentialCorrection t (i : ℝ)) := by
  unfold fullRoundingError
  rw [angleAverage_sub (intervalIntegrable_roundedPotentialTerm ht i)
    (intervalIntegrable_continuousLogTerm t i)]
  unfold continuousLogTerm
  rw [angleAverage_log_cos_eq_potential ht i]

theorem abs_angleAverage_fullRoundingError_le_components {t : ℝ} (ht : 0 < t) (i : ℤ) :
    |angleAverage (fullRoundingError t i)| ≤
      angleAverage (farRoundingMajorant t i) + angleAverage (nearRoundedTerm t i) +
        angleAverage (nearLogTerm t i) := by
  have hdecomp : angleAverage (fullRoundingError t i) =
      angleAverage (farRoundingError t i) + angleAverage (nearRoundedTerm t i) -
        angleAverage (nearSignedLogTerm t i) := by
    calc
      _ = angleAverage (fun θ => farRoundingError t i θ + nearRoundedTerm t i θ -
          nearSignedLogTerm t i θ) := by
        apply congrArg angleAverage
        funext θ
        exact fullRoundingError_eq_far_add_near_sub t i θ
      _ = _ := by
        rw [angleAverage_sub ((intervalIntegrable_farRoundingError ht i).add
          (intervalIntegrable_nearRoundedTerm ht i))
          (intervalIntegrable_nearSignedLogTerm t i),
          angleAverage_add (intervalIntegrable_farRoundingError ht i)
            (intervalIntegrable_nearRoundedTerm ht i)]
  have hfar := abs_angleAverage_le (farRoundingError t i)
  have hnearR : |angleAverage (nearRoundedTerm t i)| = angleAverage (nearRoundedTerm t i) :=
    abs_of_nonneg (angleAverage_nonneg (fun θ hθ => nearRoundedTerm_nonneg t i θ))
  have hnearS : |angleAverage (nearSignedLogTerm t i)| ≤ angleAverage (nearLogTerm t i) := by
    calc
      _ ≤ angleAverage (fun θ => |nearSignedLogTerm t i θ|) := abs_angleAverage_le _
      _ = _ := by
        apply congrArg angleAverage
        funext θ
        exact abs_nearSignedLogTerm_eq_nearLogTerm t i θ
  have hfarMaj : angleAverage (fun θ => |farRoundingError t i θ|) ≤
      angleAverage (farRoundingMajorant t i) := by
    apply angleAverage_mono (intervalIntegrable_farRoundingError ht i).abs
      (intervalIntegrable_farRoundingMajorant t i)
    intro θ hθ
    exact abs_farRoundingError_le t i θ
  rw [hdecomp]
  calc
    _ ≤ |angleAverage (farRoundingError t i) + angleAverage (nearRoundedTerm t i)| +
        |angleAverage (nearSignedLogTerm t i)| := abs_sub _ _
    _ ≤ (|angleAverage (farRoundingError t i)| + |angleAverage (nearRoundedTerm t i)|) +
        |angleAverage (nearSignedLogTerm t i)| := by
      exact add_le_add (abs_add_le (angleAverage (farRoundingError t i))
        (angleAverage (nearRoundedTerm t i))) le_rfl
    _ ≤ _ := by rw [hnearR]; linarith

theorem sum_angleAverage_farRoundingMajorant_le (S : Finset ℤ) (t : ℝ) :
    (∑ i ∈ S, angleAverage (farRoundingMajorant t i)) ≤ farFirstVariationBound := by
  let F : ℤ → ℝ → ℝ := farRoundingMajorant t
  have hF : ∀ i ∈ S, IntervalIntegrable (F i) volume 0 Real.pi := by
    intro i hi
    exact intervalIntegrable_farRoundingMajorant t i
  have hsumI : IntervalIntegrable (fun θ => ∑ i ∈ S, F i θ) volume 0 Real.pi := by
    have H := IntervalIntegrable.sum S hF
    apply H.congr
    intro θ hθ
    simp
  have hpoint (θ : ℝ) : (∑ i ∈ S, F i θ) ≤ farFirstVariationBound := by
    let T := S.filter (fun i : ℤ => 2 < |(i : ℝ) - 2 * t * Real.cos θ|)
    have hEq : (∑ i ∈ S, F i θ) =
        ∑ i ∈ T, 2 / ((i : ℝ) - 2 * t * Real.cos θ) ^ 2 := by
      simp only [F, T, farRoundingMajorant, Finset.sum_filter]
    rw [hEq]
    exact sum_farField_error_le T (2 * t * Real.cos θ) (fun i hi =>
      (Finset.mem_filter.mp hi).2)
  calc
    _ = angleAverage (fun θ => ∑ i ∈ S, F i θ) := (angleAverage_sum S F hF).symm
    _ ≤ angleAverage (fun _ => farFirstVariationBound) :=
      angleAverage_mono hsumI intervalIntegrable_const (fun θ hθ => hpoint θ)
    _ = farFirstVariationBound := angleAverage_const _

theorem sum_angleAverage_nearRoundedTerm_le {t : ℝ} (ht : 0 < t) (S : Finset ℤ) :
    (∑ i ∈ S, angleAverage (nearRoundedTerm t i)) ≤ roundedNearFirstVariationBound := by
  let F : ℤ → ℝ → ℝ := nearRoundedTerm t
  have hF : ∀ i ∈ S, IntervalIntegrable (F i) volume 0 Real.pi := by
    intro i hi
    exact intervalIntegrable_nearRoundedTerm ht i
  have hsumI : IntervalIntegrable (fun θ => ∑ i ∈ S, F i θ) volume 0 Real.pi := by
    have H := IntervalIntegrable.sum S hF
    apply H.congr
    intro θ hθ
    simp
  have hpoint (θ : ℝ) : (∑ i ∈ S, F i θ) ≤ roundedNearFirstVariationBound := by
    let T := S.filter (fun i : ℤ => |(i : ℝ) - 2 * t * Real.cos θ| ≤ 2)
    have hEq : (∑ i ∈ S, F i θ) = ∑ i ∈ T, roundedPotentialTerm t i θ := by
      simp only [F, T, nearRoundedTerm, Finset.sum_filter]
    rw [hEq]
    calc
      _ ≤ ∑ i ∈ T, Real.log 3 := by
        apply Finset.sum_le_sum
        intro i hi
        exact roundedLogDistance_le_log_three_of_near (Finset.mem_filter.mp hi).2
      _ = T.card * Real.log 3 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * Real.log 3 := by
        apply mul_le_mul_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
        exact_mod_cast card_nearSites_le_five S (2 * t * Real.cos θ)
      _ = roundedNearFirstVariationBound := rfl
  calc
    _ = angleAverage (fun θ => ∑ i ∈ S, F i θ) := (angleAverage_sum S F hF).symm
    _ ≤ angleAverage (fun _ => roundedNearFirstVariationBound) :=
      angleAverage_mono hsumI intervalIntegrable_const (fun θ hθ => hpoint θ)
    _ = roundedNearFirstVariationBound := angleAverage_const _

theorem sum_angleAverage_nearLogTerm_le {t : ℝ} (ht : 0 < t) (S : Finset ℤ) :
    (∑ i ∈ S, angleAverage (nearLogTerm t i)) ≤ densityNearFirstVariationBound t := by
  calc
    _ = ∑ i ∈ S, (1 / Real.pi) * ∫ y in (i : ℝ) - 2..(i : ℝ) + 2,
        nearWindowLog (i : ℝ) y * scaledArcsineDensity t y := by
      apply Finset.sum_congr rfl
      intro i hi
      exact angleAverage_nearWindowLog_eq_density ht
    _ = (1 / Real.pi) * ∑ i ∈ S, ∫ y in (i : ℝ) - 2..(i : ℝ) + 2,
        nearWindowLog (i : ℝ) y * scaledArcsineDensity t y := by rw [Finset.mul_sum]
    _ ≤ (1 / Real.pi) * (bulkNearFieldBound t + 12 * endpointNearFieldBound t) :=
      mul_le_mul_of_nonneg_left (sum_nearWindowLog_mul_density_le S t ht) (by positivity)
    _ = densityNearFirstVariationBound t := rfl

/-- The complete finite first-variation estimate.  Every finite partial sum is
bounded by the same explicit expression, independently of the index set. -/
theorem sum_abs_angleAverage_fullRoundingError_le {t : ℝ} (ht : 0 < t) (S : Finset ℤ) :
    (∑ i ∈ S, |angleAverage (fullRoundingError t i)|) ≤ firstVariationBound t := by
  calc
    _ ≤ ∑ i ∈ S, (angleAverage (farRoundingMajorant t i) +
        angleAverage (nearRoundedTerm t i) + angleAverage (nearLogTerm t i)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact abs_angleAverage_fullRoundingError_le_components ht i
    _ = (∑ i ∈ S, angleAverage (farRoundingMajorant t i)) +
        (∑ i ∈ S, angleAverage (nearRoundedTerm t i)) +
          ∑ i ∈ S, angleAverage (nearLogTerm t i) := by
      simp only [Finset.sum_add_distrib]
    _ ≤ farFirstVariationBound + roundedNearFirstVariationBound +
        densityNearFirstVariationBound t := by
      exact add_le_add
        (add_le_add (sum_angleAverage_farRoundingMajorant_le S t)
          (sum_angleAverage_nearRoundedTerm_le ht S))
        (sum_angleAverage_nearLogTerm_le ht S)
    _ = firstVariationBound t := rfl

end LargestTypicalDegrees
