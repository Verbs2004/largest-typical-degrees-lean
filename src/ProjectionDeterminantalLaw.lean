/-
Finite configuration laws with a projection-determinant generating function.

This file proves mixed inclusion/avoidance correlations from the generating
function alone. It deliberately keeps the generating-function identity as an
explicit hypothesis: constructing the BOO Poissonized Plancherel law and
identifying its generating function is a separate theorem.
-/
import Mathlib

open scoped BigOperators Matrix ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


/-- The real configuration weight of a finite probability mass function. -/
noncomputable def configurationWeight (p : PMF (Finset ι)) (s : Finset ι) : ℝ :=
  (p s).toReal

/-- The exact-configuration generating function in real variables. -/
noncomputable def configurationGenerating (p : PMF (Finset ι)) (z : ι → ℝ) : ℝ :=
  ∑ s : Finset ι, configurationWeight p s * ∏ i ∈ s, z i

/-- A real form of the projection tilt already used for strong Rayleigh. -/
noncomputable def realProjectionTilt (K : Matrix ι ι ℝ) (z : ι → ℝ) : Matrix ι ι ℝ :=
  1 + Matrix.diagonal (fun i => z i - 1) * K

/-- A configuration law has the projection-generating property when its exact
subset probabilities have the projection determinant as generating function. -/
def HasProjectionGenerating (p : PMF (Finset ι)) (K : Matrix ι ι ℝ) : Prop :=
  ∀ z : ι → ℝ, configurationGenerating p z = (realProjectionTilt K z).det

/-- The matrix obtained by putting kernel rows at required sites, complementary
kernel rows at avoided sites, and identity rows everywhere else. -/
noncomputable def projectionCorrelationMatrix
    (K : Matrix ι ι ℝ) (A B : Finset ι) : Matrix ι ι ℝ :=
  Matrix.of (A.piecewise K.row (B.piecewise (1 - K).row (1 : Matrix ι ι ℝ).row))

/-- The total weight of configurations containing `A` and avoiding `B`. -/
noncomputable def mixedConfigurationWeight
    (p : PMF (Finset ι)) (A B : Finset ι) : ℝ :=
  ∑ s : Finset ι, if A ⊆ s ∧ Disjoint s B then configurationWeight p s else 0

/-- Principal minor on a finite set of sites. -/
noncomputable def principalMinor (K : Matrix ι ι ℝ) (A : Finset ι) : ℝ :=
  (K.submatrix ((↑) : A → ι) ((↑) : A → ι)).det

omit [Fintype ι] in
/-- Binary variables select configurations disjoint from the zero set. -/
lemma prod_zeroOne_eq_indicator (s B : Finset ι) :
    (∏ i ∈ s, if i ∈ B then (0 : ℝ) else 1) =
      if Disjoint s B then 1 else 0 := by
  classical
  by_cases h : Disjoint s B
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro i hi
    have hiB : i ∉ B := Finset.disjoint_left.mp h hi
    simp [hiB]
  · obtain ⟨i, his, hiB⟩ := Finset.not_disjoint_iff.mp h
    rw [if_neg h]
    apply Finset.prod_eq_zero his
    simp [hiB]

/-- Evaluating a projection tilt at zeros on `B` and ones elsewhere gives the
pure avoidance correlation matrix. -/
lemma realProjectionTilt_zeroOne (K : Matrix ι ι ℝ) (B : Finset ι) :
    realProjectionTilt K (fun i => if i ∈ B then 0 else 1) =
      projectionCorrelationMatrix K ∅ B := by
  ext i j
  by_cases hiB : i ∈ B <;>
    simp [realProjectionTilt, projectionCorrelationMatrix, Matrix.mul_apply,
      Matrix.diagonal, Matrix.one_apply, hiB, sub_eq_add_neg]

/-- Avoidance probabilities are the determinant with complementary kernel rows. -/
theorem mixedConfigurationWeight_empty_left
    {p : PMF (Finset ι)} {K : Matrix ι ι ℝ}
    (hgen : HasProjectionGenerating p K) (B : Finset ι) :
    mixedConfigurationWeight p ∅ B =
      (projectionCorrelationMatrix K ∅ B).det := by
  rw [← realProjectionTilt_zeroOne K B, ← hgen]
  unfold mixedConfigurationWeight configurationGenerating
  apply Finset.sum_congr rfl
  intro s hs
  rw [prod_zeroOne_eq_indicator]
  by_cases h : Disjoint s B <;> simp [h]

/-- Splitting on whether one additional site is present gives the mixed-weight
recursion. -/
lemma mixedConfigurationWeight_insert_left
    (p : PMF (Finset ι)) (a : ι) (A B : Finset ι) :
    mixedConfigurationWeight p (insert a A) B =
      mixedConfigurationWeight p A B - mixedConfigurationWeight p A (insert a B) := by
  classical
  unfold mixedConfigurationWeight
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases hAs : A ⊆ s
  · by_cases hsB : Disjoint s B
    · by_cases has : a ∈ s
      · have hins : insert a A ⊆ s :=
          Finset.insert_subset_iff.mpr ⟨has, hAs⟩
        have hnot : ¬ Disjoint s (insert a B) := by
          rw [Finset.not_disjoint_iff]
          exact ⟨a, has, Finset.mem_insert_self a B⟩
        simp [hAs, hsB, hins, hnot]
      · have hnotins : ¬ insert a A ⊆ s := by
          intro h
          exact has (h (Finset.mem_insert_self a A))
        have hdisins : Disjoint s (insert a B) := by
          simp [Finset.disjoint_insert_right, has, hsB]
        simp [hAs, hsB, hnotins, hdisins]
    · have hdisins : ¬ Disjoint s (insert a B) := by
        intro h
        exact hsB (h.mono_right (Finset.subset_insert a B))
      simp [hAs, hsB, hdisins]
  · have hnotins : ¬ insert a A ⊆ s := by
      intro h
      exact hAs ((Finset.subset_insert a A).trans h)
    simp [hAs, hnotins]

/-- The determinant counterpart of the mixed-weight recursion. -/
lemma det_projectionCorrelationMatrix_insert_left
    (K : Matrix ι ι ℝ) {a : ι} {A B : Finset ι}
    (ha : a ∉ A) (haB : a ∉ B) :
    (projectionCorrelationMatrix K A B).det =
      (projectionCorrelationMatrix K (insert a A) B).det +
        (projectionCorrelationMatrix K A (insert a B)).det := by
  let M := projectionCorrelationMatrix K A B
  have h := Matrix.det_updateRow_add M a (K.row a) ((1 - K).row a)
  have hzero : M.updateRow a (K.row a + (1 - K).row a) = M := by
    ext i j
    by_cases hi : i = a
    · subst i
      simp [M, projectionCorrelationMatrix, ha, haB, Matrix.updateRow, Function.update,
        Matrix.one_apply]
    · simp [M, projectionCorrelationMatrix, Matrix.updateRow, Function.update, hi]
  have hrequired : M.updateRow a (K.row a) =
      projectionCorrelationMatrix K (insert a A) B := by
    ext i j
    by_cases hi : i = a
    · subst i
      simp [M, projectionCorrelationMatrix, Matrix.updateRow, Function.update]
    · simp [M, projectionCorrelationMatrix, Matrix.updateRow, Function.update, hi]
  have havoided : M.updateRow a ((1 - K).row a) =
      projectionCorrelationMatrix K A (insert a B) := by
    ext i j
    by_cases hi : i = a
    · subst i
      simp [M, projectionCorrelationMatrix, ha, Matrix.updateRow, Function.update]
    · simp [M, projectionCorrelationMatrix, Matrix.updateRow, Function.update,
        Finset.piecewise, hi]
  rwa [hzero, hrequired, havoided] at h

/-- **Mixed determinant correlations.**  Every required/avoided finite-site
moment of a configuration law with projection generating function is the
corresponding row-replaced determinant. -/
theorem mixedConfigurationWeight_eq_det
    {p : PMF (Finset ι)} {K : Matrix ι ι ℝ}
    (hgen : HasProjectionGenerating p K) :
    ∀ (A B : Finset ι), Disjoint A B →
      mixedConfigurationWeight p A B = (projectionCorrelationMatrix K A B).det := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
      intro B hAB
      exact mixedConfigurationWeight_empty_left hgen B
  | @insert a A ha ih =>
      intro B hdis
      have haB : a ∉ B := by
        exact Finset.disjoint_left.mp hdis (Finset.mem_insert_self a A)
      have hAB : Disjoint A B :=
        hdis.mono_left (Finset.subset_insert a A)
      have hAins : Disjoint A (insert a B) := by
        simp [Finset.disjoint_insert_right, ha, hAB]
      rw [mixedConfigurationWeight_insert_left, ih B hAB, ih (insert a B) hAins]
      have hdet := det_projectionCorrelationMatrix_insert_left K ha haB
      linarith

/-- The ordinary determinantal correlation formula: the probability that all
sites in `A` occur is the principal minor indexed by `A`. -/
theorem mixedConfigurationWeight_eq_principalMinor
    {p : PMF (Finset ι)} {K : Matrix ι ι ℝ}
    (hgen : HasProjectionGenerating p K) (A : Finset ι) :
    mixedConfigurationWeight p A ∅ = principalMinor K A := by
  rw [mixedConfigurationWeight_eq_det hgen A ∅ (Finset.disjoint_empty_right A)]
  simpa [projectionCorrelationMatrix, principalMinor] using
    Matrix.det_piecewise_one_eq_submatrix_det K A

/-- Real probability of a finite required/avoided event, as a sum of point
masses. -/
theorem pmfMeasureReal_mixedConfigurationEvent
    (p : PMF (Finset ι)) [MeasurableSpace (Finset ι)]
    [MeasurableSingletonClass (Finset ι)] (A B : Finset ι) :
    p.toMeasure.real {s | A ⊆ s ∧ Disjoint s B} =
      mixedConfigurationWeight p A B := by
  rw [measureReal_def, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
  · unfold mixedConfigurationWeight
    apply Finset.sum_congr rfl
    intro s hs
    by_cases h : A ⊆ s ∧ Disjoint s B <;>
      simp [Set.indicator, h, configurationWeight]
  · intro s hs
    by_cases h : s ∈ {s : Finset ι | A ⊆ s ∧ Disjoint s B} <;>
      simp [Set.indicator, h, p.apply_ne_top]

/-- **PMF form of the determinant correlation law.** -/
theorem pmfMeasureReal_required_eq_principalMinor
    {p : PMF (Finset ι)} {K : Matrix ι ι ℝ}
    (hgen : HasProjectionGenerating p K) [MeasurableSpace (Finset ι)]
    [MeasurableSingletonClass (Finset ι)] (A : Finset ι) :
    p.toMeasure.real {s | A ⊆ s} = principalMinor K A := by
  have h := pmfMeasureReal_mixedConfigurationEvent p A ∅
  simp only [Finset.disjoint_empty_right, and_true] at h
  rw [h]
  exact mixedConfigurationWeight_eq_principalMinor hgen A

/-- **PMF form of mixed determinant correlations.** -/
theorem pmfMeasureReal_mixed_eq_det
    {p : PMF (Finset ι)} {K : Matrix ι ι ℝ}
    (hgen : HasProjectionGenerating p K) [MeasurableSpace (Finset ι)]
    [MeasurableSingletonClass (Finset ι)] {A B : Finset ι}
    (hAB : Disjoint A B) :
    p.toMeasure.real {s | A ⊆ s ∧ Disjoint s B} =
      (projectionCorrelationMatrix K A B).det := by
  rw [pmfMeasureReal_mixedConfigurationEvent]
  exact mixedConfigurationWeight_eq_det hgen A B hAB

/-- Generating functions transform by pushforward in the expected way. -/
lemma configurationGenerating_map {α : Type*} [Fintype α]
    (p : PMF α) (f : α → Finset ι) (z : ι → ℝ) :
    configurationGenerating (p.map f) z =
      ∑ a, (p a).toReal * ∏ i ∈ f a, z i := by
  classical
  unfold configurationGenerating
  have hreal (s : Finset ι) :
      ((∑ a, @ite ℝ≥0∞ (s = f a) (Classical.propDecidable (s = f a))
        (p a) 0 : ℝ≥0∞)).toReal =
        ∑ a, @ite ℝ (s = f a) (Classical.propDecidable (s = f a))
          ((p a).toReal) 0 := by
    rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro a ha
      by_cases h : s = f a <;> simp [h]
    · intro a ha
      by_cases h : s = f a
      · simpa [h] using p.apply_ne_top a
      · rw [if_neg h]
        exact ENNReal.zero_ne_top
  simp_rw [configurationWeight, PMF.map_apply]
  simp_rw [tsum_fintype]
  calc
    _ = ∑ s : Finset ι, (∑ a, @ite ℝ (s = f a)
          (Classical.propDecidable (s = f a)) ((p a).toReal) 0) *
          ∏ i ∈ s, z i := by
      apply Finset.sum_congr rfl
      intro s hs
      exact congrArg (fun t : ℝ => t * ∏ i ∈ s, z i) (hreal s)
    _ = _ := by
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      simp

/-- The probability law on sites with weights `v i ^ 2`. -/
noncomputable def squaredSitePMF (v : ι → ℝ) (hv : ∑ i, v i ^ 2 = 1) : PMF ι :=
  PMF.ofFintype (fun i => ENNReal.ofReal (v i ^ 2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (v i)), hv]
    norm_num)

omit [DecidableEq ι] in
@[simp] lemma squaredSitePMF_apply (v : ι → ℝ) (hv : ∑ i, v i ^ 2 = 1) (i : ι) :
    squaredSitePMF v hv i = ENNReal.ofReal (v i ^ 2) := rfl

/-- A random singleton whose site has squared-amplitude probability. -/
noncomputable def rankOneConfigurationPMF
    (v : ι → ℝ) (hv : ∑ i, v i ^ 2 = 1) : PMF (Finset ι) :=
  (squaredSitePMF v hv).map (fun i => {i})

/-- Generating function of the rank-one random singleton law. -/
lemma configurationGenerating_rankOne
    (v : ι → ℝ) (hv : ∑ i, v i ^ 2 = 1) (z : ι → ℝ) :
    configurationGenerating (rankOneConfigurationPMF v hv) z =
      ∑ i, z i * v i ^ 2 := by
  rw [rankOneConfigurationPMF, configurationGenerating_map]
  apply Finset.sum_congr rfl
  intro i hi
  simp [squaredSitePMF, ENNReal.toReal_ofReal (sq_nonneg (v i)), mul_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- The unit outer-product matrix is symmetric and idempotent. -/
lemma vecMulVec_self_transpose (v : ι → ℝ) :
    (Matrix.vecMulVec v v)ᵀ = Matrix.vecMulVec v v := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

omit [DecidableEq ι] in
lemma vecMulVec_self_mul_self (v : ι → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    Matrix.vecMulVec v v * Matrix.vecMulVec v v = Matrix.vecMulVec v v := by
  ext i j
  calc
    (Matrix.vecMulVec v v * Matrix.vecMulVec v v) i j =
        v i * (∑ x, v x * v x) * v j := by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = Matrix.vecMulVec v v i j := by
      have hsum : ∑ x, v x * v x = 1 := by simpa [pow_two] using hv
      rw [hsum]
      simp [Matrix.vecMulVec_apply]

/-- Determinant of a tilted rank-one projection, by the matrix determinant
lemma. -/
lemma det_realProjectionTilt_vecMulVec
    (v : ι → ℝ) (hv : ∑ i, v i ^ 2 = 1) (z : ι → ℝ) :
    (realProjectionTilt (Matrix.vecMulVec v v) z).det = ∑ i, z i * v i ^ 2 := by
  have hmul : Matrix.diagonal (fun i => z i - 1) * Matrix.vecMulVec v v =
      Matrix.replicateCol Unit (fun i => (z i - 1) * v i) *
        Matrix.replicateRow Unit v := by
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal, Matrix.vecMulVec,
      Matrix.replicateCol, Matrix.replicateRow]
    ring
  unfold realProjectionTilt
  rw [hmul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct]
  have hsum : (∑ i, v i * ((z i - 1) * v i)) =
      (∑ i, z i * v i ^ 2) - 1 := by
    calc
      _ = ∑ i, (z i * v i ^ 2 - v i ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (∑ i, z i * v i ^ 2) - ∑ i, v i ^ 2 := by
        rw [Finset.sum_sub_distrib]
      _ = _ := by rw [hv]
  rw [hsum]
  ring

/-- **Unconditional rank-one projection law.**  The random singleton with site
probabilities `v i ^ 2` has exactly the generating determinant of the unit
outer-product projection. -/
theorem hasProjectionGenerating_rankOne
    (v : ι → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    HasProjectionGenerating (rankOneConfigurationPMF v hv)
      (Matrix.vecMulVec v v) := by
  intro z
  rw [configurationGenerating_rankOne v hv z,
    det_realProjectionTilt_vecMulVec v hv z]

omit [Fintype ι] in
/-- A singleton principal minor is the corresponding diagonal entry. -/
lemma principalMinor_singleton (K : Matrix ι ι ℝ) (a : ι) :
    principalMinor K {a} = K a a := by
  simp [principalMinor]

/-- Full correlation formula for the explicit rank-one law. -/
theorem pmfMeasureReal_required_rankOne
    (v : ι → ℝ) (hv : ∑ i, v i ^ 2 = 1) [MeasurableSpace (Finset ι)]
    [MeasurableSingletonClass (Finset ι)] (A : Finset ι) :
    (rankOneConfigurationPMF v hv).toMeasure.real {s | A ⊆ s} =
      principalMinor (Matrix.vecMulVec v v) A :=
  pmfMeasureReal_required_eq_principalMinor
    (hasProjectionGenerating_rankOne v hv) A

/-- One-site correlation for the explicit rank-one law. -/
theorem pmfMeasureReal_site_rankOne
    (v : ι → ℝ) (hv : ∑ i, v i ^ 2 = 1) [MeasurableSpace (Finset ι)]
    [MeasurableSingletonClass (Finset ι)] (a : ι) :
    (rankOneConfigurationPMF v hv).toMeasure.real {s | a ∈ s} = v a ^ 2 := by
  have h := pmfMeasureReal_required_rankOne v hv {a}
  simpa [principalMinor_singleton, Matrix.vecMulVec_apply, pow_two] using h

/-- The diagonal projection onto a finite set of coordinates. -/
noncomputable def diagonalProjection (R : Finset ι) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => if i ∈ R then 1 else 0)

/-- The deterministic configuration supported at `R`. -/
noncomputable def diagonalProjectionConfigurationPMF (R : Finset ι) : PMF (Finset ι) :=
  PMF.pure R

lemma configurationGenerating_pure (R : Finset ι) (z : ι → ℝ) :
    configurationGenerating (PMF.pure R) z = ∏ i ∈ R, z i := by
  classical
  simp [configurationGenerating, configurationWeight, PMF.pure_apply,
    apply_ite ENNReal.toReal]

/-- Generating determinant of a diagonal projection. -/
lemma det_realProjectionTilt_diagonalProjection (R : Finset ι) (z : ι → ℝ) :
    (realProjectionTilt (diagonalProjection R) z).det = ∏ i ∈ R, z i := by
  classical
  unfold realProjectionTilt diagonalProjection
  rw [Matrix.diagonal_mul_diagonal]
  have hmat : (1 : Matrix ι ι ℝ) +
      Matrix.diagonal (fun i => (z i - 1) * if i ∈ R then 1 else 0) =
      Matrix.diagonal (fun i => 1 + (z i - 1) * if i ∈ R then 1 else 0) := by
    ext i j
    by_cases hij : i = j <;>
      simp [Matrix.diagonal, hij]
  rw [hmat, Matrix.det_diagonal]
  have hf : (fun i => 1 + (z i - 1) * if i ∈ R then 1 else 0) =
      (fun i => if i ∈ R then z i else 1) := by
    funext i
    by_cases hi : i ∈ R <;> simp [hi]
  rw [hf]
  simp [Finset.prod_ite_mem]

/-- **Unconditional diagonal projection law, of arbitrary cardinality.** -/
theorem hasProjectionGenerating_diagonalProjection (R : Finset ι) :
    HasProjectionGenerating (diagonalProjectionConfigurationPMF R)
      (diagonalProjection R) := by
  intro z
  rw [diagonalProjectionConfigurationPMF, configurationGenerating_pure,
    det_realProjectionTilt_diagonalProjection]

section FactorProjections

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

/-- Weinstein–Aronszajn reduction of a factored projection tilt to a finite
matrix on the projection range. -/
lemma det_realProjectionTilt_factor
    (B : Matrix ι ρ ℝ) (hB : Bᵀ * B = 1) (z : ι → ℝ) :
    (realProjectionTilt (B * Bᵀ) z).det =
      (Bᵀ * Matrix.diagonal z * B).det := by
  unfold realProjectionTilt
  rw [← Matrix.mul_assoc, Matrix.det_one_add_mul_comm]
  congr 1
  have hdiag : Matrix.diagonal z =
      (1 : Matrix ι ι ℝ) + Matrix.diagonal (fun i => z i - 1) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  calc
    1 + Bᵀ * (Matrix.diagonal (fun i => z i - 1) * B) =
        Bᵀ * B + Bᵀ * (Matrix.diagonal (fun i => z i - 1) * B) := by rw [hB]
    _ = Bᵀ * (1 + Matrix.diagonal (fun i => z i - 1)) * B := by
      have hfun : (fun i => z i - 1) = (fun i => -1 + z i) := by
        funext i
        ring
      rw [hfun]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = Bᵀ * Matrix.diagonal z * B := by rw [← hdiag]

omit [Fintype ι] [DecidableEq ρ] in
/-- A principal minor of a factored projection is the determinant of the
corresponding Gram matrix of selected rows. -/
lemma principalMinor_factor (B : Matrix ι ρ ℝ) (A : Finset ι) :
    principalMinor (B * Bᵀ) A =
      ((B.submatrix ((↑) : A → ι) id) *
        (B.submatrix ((↑) : A → ι) id)ᵀ).det := by
  unfold principalMinor
  congr 1

omit [DecidableEq ρ] in
/-- Principal minors of factored projections are nonnegative. -/
lemma principalMinor_factor_nonneg (B : Matrix ι ρ ℝ) (A : Finset ι) :
    0 ≤ principalMinor (B * Bᵀ) A := by
  rw [principalMinor_factor]
  have h := Matrix.PosSemidef.det_nonneg
    (Matrix.posSemidef_self_mul_conjTranspose (B.submatrix ((↑) : A → ι) id))
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h

end FactorProjections

end LargestTypicalDegrees.Concentration
