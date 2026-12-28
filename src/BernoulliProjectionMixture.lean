/-
Varying-cardinality determinantal laws from Bernoulli mixtures of projection
laws.  If `Bᵀ * B = 1` and all `r i` lie in `[0,1]`, this constructs a PMF whose
kernel is `B * diagonal r * Bᵀ`.  No idempotence of that kernel is assumed.
-/
import GeneralFactoredProjectionLaw
import DeterminantalExpansion

open scoped BigOperators Matrix ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ρ] [DecidableEq ρ]

/-- Bernoulli subset weight with success probabilities `r`. -/
noncomputable def bernoulliSubsetWeight (r : ρ → ℝ) (T : Finset ρ) : ℝ :=
  subsetWeight r (fun i => 1 - r i) T

lemma bernoulliSubsetWeight_nonneg {r : ρ → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i ≤ 1) (T : Finset ρ) : 0 ≤ bernoulliSubsetWeight r T := by
  exact subsetWeight_nonneg hr0 (fun i => sub_nonneg.mpr (hr1 i)) T

lemma sum_bernoulliSubsetWeight (r : ρ → ℝ) : ∑ T : Finset ρ, bernoulliSubsetWeight r T = 1 := by
  unfold bernoulliSubsetWeight
  rw [sum_subsetWeight]
  simp

/-- Independent selection of range indices with success probabilities `r`. -/
noncomputable def bernoulliSubsetPMF (r : ρ → ℝ) (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i ≤ 1) : PMF (Finset ρ) :=
  PMF.ofFintype (fun T => ENNReal.ofReal (bernoulliSubsetWeight r T)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun T _ => bernoulliSubsetWeight_nonneg hr0 hr1 T), sum_bernoulliSubsetWeight]
    norm_num)

@[simp] lemma bernoulliSubsetPMF_apply (r : ρ → ℝ) (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i ≤ 1) (T : Finset ρ) :
    bernoulliSubsetPMF r hr0 hr1 T = ENNReal.ofReal (bernoulliSubsetWeight r T) := rfl

/-- Real generating functions commute with a finite `PMF.bind`. -/
lemma configurationGenerating_bind {α : Type*} [Fintype α]
    (p : PMF α) (f : α → PMF (Finset ι)) (z : ι → ℝ) :
    configurationGenerating (p.bind f) z =
      ∑ a, (p a).toReal * configurationGenerating (f a) z := by
  classical
  have hreal (S : Finset ι) :
      ((∑ a, p a * f a S : ℝ≥0∞)).toReal =
        ∑ a, (p a).toReal * ((f a) S).toReal := by
    rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro a ha
      exact ENNReal.toReal_mul
    · intro a ha
      exact ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top S)
  unfold configurationGenerating configurationWeight
  simp_rw [PMF.bind_apply, tsum_fintype]
  simp_rw [hreal]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]

/-- The columns of `B` selected by a subset of range indices. -/
noncomputable def selectedColumns (B : Matrix ι ρ ℝ) (T : Finset ρ) : Matrix ι T ℝ :=
  B.submatrix id Subtype.val

lemma selectedColumns_gram (B : Matrix ι ρ ℝ) (hB : Bᵀ * B = 1) (T : Finset ρ) :
    (selectedColumns B T)ᵀ * selectedColumns B T = 1 := by
  ext a b
  change (∑ x : ι, B x a.1 * B x b.1) = (1 : Matrix T T ℝ) a b
  have h := congrArg (fun M : Matrix ρ ρ ℝ => M a.1 b.1) hB
  change (∑ x : ι, B x a.1 * B x b.1) = (1 : Matrix ρ ρ ℝ) a.1 b.1 at h
  rw [h]
  by_cases hab : a = b
  · subst b; simp only [Matrix.one_apply, if_pos rfl]
  · have hv : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    rw [Matrix.one_apply_ne hv, Matrix.one_apply_ne hab]

lemma selectedColumns_diagonal_mul (B : Matrix ι ρ ℝ) (T : Finset ρ) (z : ι → ℝ) :
    (selectedColumns B T)ᵀ * Matrix.diagonal z * selectedColumns B T =
      (Bᵀ * Matrix.diagonal z * B).submatrix Subtype.val Subtype.val := by
  ext a b
  simp [selectedColumns, Matrix.mul_apply, Matrix.diagonal]

/-- **Canonical Bernoulli mixture of projection laws.**  First select a random
set of columns of `B`, then sample the fixed-cardinality projection law of those
columns. -/
noncomputable def bernoulliProjectionMixturePMF (B : Matrix ι ρ ℝ)
    (hB : Bᵀ * B = 1) (r : ρ → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) :
    PMF (Finset ι) :=
  (bernoulliSubsetPMF r hr0 hr1).bind fun T =>
    factoredProjectionPMF (selectedColumns B T) (selectedColumns_gram B hB T)

/-- Determinant form of the Bernoulli tilt on the range coordinates. -/
lemma det_realProjectionTilt_diagonal_factor (B : Matrix ι ρ ℝ)
    (hB : Bᵀ * B = 1) (r : ρ → ℝ) (z : ι → ℝ) :
    (realProjectionTilt (B * Matrix.diagonal r * Bᵀ) z).det =
      (Matrix.diagonal (fun i => 1 - r i) + Matrix.diagonal r *
        (Bᵀ * Matrix.diagonal z * B)).det := by
  let R := Matrix.diagonal r
  let Q := Matrix.diagonal (fun i => 1 - r i)
  let Z := Matrix.diagonal z
  let W := Matrix.diagonal (fun i => z i - 1)
  have hQR : Q + R = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [Q, R, Matrix.diagonal]
    · simp [Q, R, Matrix.diagonal, hij]
  have hZW : Z = 1 + W := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [Z, W, Matrix.diagonal]
    · simp [Z, W, Matrix.diagonal, hij]
  have hmatrix : Q + R * (Bᵀ * Z * B) = 1 + R * Bᵀ * W * B := by
    rw [hZW]
    calc
      Q + R * (Bᵀ * (1 + W) * B) =
          Q + R * (Bᵀ * B) + R * (Bᵀ * W * B) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_assoc]
        rw [add_assoc]
      _ = Q + R * 1 + R * (Bᵀ * W * B) := by rw [hB]
      _ = 1 + R * Bᵀ * W * B := by
        simp only [mul_one, hQR, Matrix.mul_assoc]
  unfold realProjectionTilt
  change (1 + W * (B * R * Bᵀ)).det = (Q + R * (Bᵀ * Z * B)).det
  rw [show W * (B * R * Bᵀ) = (W * B) * (R * Bᵀ) by
    simp only [Matrix.mul_assoc]]
  rw [Matrix.det_one_add_mul_comm]
  rw [← Matrix.mul_assoc, ← hmatrix]

/-- **Generating determinant of the Bernoulli projection mixture.** -/
theorem hasProjectionGenerating_bernoulliProjectionMixture
    (B : Matrix ι ρ ℝ) (hB : Bᵀ * B = 1) (r : ρ → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) :
    HasProjectionGenerating (bernoulliProjectionMixturePMF B hB r hr0 hr1)
      (B * Matrix.diagonal r * Bᵀ) := by
  classical
  intro z
  rw [bernoulliProjectionMixturePMF, configurationGenerating_bind]
  simp_rw [bernoulliSubsetPMF_apply,
    ENNReal.toReal_ofReal (bernoulliSubsetWeight_nonneg hr0 hr1 _)]
  calc
    (∑ T, bernoulliSubsetWeight r T *
        configurationGenerating
          (factoredProjectionPMF (selectedColumns B T)
            (selectedColumns_gram B hB T)) z) =
        ∑ T : Finset ρ, bernoulliSubsetWeight r T *
          ((Bᵀ * Matrix.diagonal z * B).submatrix
            ((↑) : T → ρ) ((↑) : T → ρ)).det := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [hasProjectionGenerating_factoredProjection
          (selectedColumns B T) (selectedColumns_gram B hB T) z,
        det_realProjectionTilt_factor (selectedColumns B T)
          (selectedColumns_gram B hB T) z,
        selectedColumns_diagonal_mul]
    _ = (Matrix.diagonal (fun i => 1 - r i) + Matrix.diagonal r *
        (Bᵀ * Matrix.diagonal z * B)).det := by
      exact sum_subsetWeight_det_submatrix (Bᵀ * Matrix.diagonal z * B) r (fun i => 1 - r i)
    _ = (realProjectionTilt (B * Matrix.diagonal r * Bᵀ) z).det :=
      (det_realProjectionTilt_diagonal_factor B hB r z).symm

/-- Required-site correlations of the varying-cardinality law. -/
theorem pmfMeasureReal_required_bernoulliProjectionMixture
    (B : Matrix ι ρ ℝ) (hB : Bᵀ * B = 1) (r : ρ → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)] (A : Finset ι) :
    (bernoulliProjectionMixturePMF B hB r hr0 hr1).toMeasure.real {s | A ⊆ s} =
      principalMinor (B * Matrix.diagonal r * Bᵀ) A :=
  pmfMeasureReal_required_eq_principalMinor
    (hasProjectionGenerating_bernoulliProjectionMixture B hB r hr0 hr1) A

/-- Mixed required/avoided correlations of the varying-cardinality law. -/
theorem pmfMeasureReal_mixed_bernoulliProjectionMixture
    (B : Matrix ι ρ ℝ) (hB : Bᵀ * B = 1) (r : ρ → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    [MeasurableSpace (Finset ι)] [MeasurableSingletonClass (Finset ι)]
    {A C : Finset ι} (hAC : Disjoint A C) :
    (bernoulliProjectionMixturePMF B hB r hr0 hr1).toMeasure.real
      {s | A ⊆ s ∧ Disjoint s C} =
        (projectionCorrelationMatrix (B * Matrix.diagonal r * Bᵀ) A C).det :=
  pmfMeasureReal_mixed_eq_det
    (hasProjectionGenerating_bernoulliProjectionMixture B hB r hr0 hr1) hAC

end LargestTypicalDegrees.Concentration
