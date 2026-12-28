/-
Transport of the canonical factored-projection law to arbitrary finite index
types.  No order on the site or range type is needed.
-/
import FactoredProjectionLaw

open scoped BigOperators Matrix ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration

/-- Canonical equivalence used only to transport the `Fin`-indexed construction. -/
noncomputable def finSiteEquiv (ι : Type*) [Fintype ι] : Fin (Fintype.card ι) ≃ ι :=
  (Fintype.equivFin ι).symm

/-- A rectangular matrix transported to canonical finite index types. -/
noncomputable def toFinProjectionFactor {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (B : Matrix ι ρ ℝ) : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ρ)) ℝ :=
  B.submatrix (finSiteEquiv ι) (finSiteEquiv ρ)

variable {ι ρ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
  [Fintype α] [DecidableEq α]

omit [DecidableEq ι] in
lemma toFinProjectionFactor_gram (B : Matrix ι ρ ℝ) (hB : Bᵀ * B = 1) :
    (toFinProjectionFactor B)ᵀ * toFinProjectionFactor B = 1 := by
  unfold toFinProjectionFactor finSiteEquiv
  change Bᵀ.submatrix _ _ * B.submatrix _ _ = 1
  rw [Matrix.submatrix_mul_equiv, hB, Matrix.submatrix_one_equiv]

omit [DecidableEq ι] [DecidableEq ρ] in
lemma toFinProjectionFactor_mul (B : Matrix ι ρ ℝ) :
    toFinProjectionFactor B * (toFinProjectionFactor B)ᵀ =
      (B * Bᵀ).submatrix (finSiteEquiv ι) (finSiteEquiv ι) := by
  unfold toFinProjectionFactor
  change B.submatrix _ _ * Bᵀ.submatrix _ _ = _
  rw [Matrix.submatrix_mul_equiv]

lemma realProjectionTilt_submatrix_equiv (K : Matrix ι ι ℝ) (e : α ≃ ι) (z : ι → ℝ) :
    realProjectionTilt (K.submatrix e e) (z ∘ e) =
      (realProjectionTilt K z).submatrix e e := by
  ext i j
  simp [realProjectionTilt, Matrix.mul_apply, Matrix.diagonal]
  by_cases hij : i = j
  · subst i
    simp
  · have heij : e i ≠ e j := e.injective.ne hij
    simp [hij, heij]

omit [Fintype ι] [Fintype α] in
/-- Principal minors are invariant under relabeling the ambient sites. -/
lemma principalMinor_submatrix_equiv (K : Matrix ι ι ℝ) (e : α ≃ ι) (S : Finset α) :
    principalMinor (K.submatrix e e) S = principalMinor K (S.map e.toEmbedding) := by
  let eS : S ≃ S.map e.toEmbedding :=
    e.subtypeEquiv (fun a => by simp)
  have hdet := Matrix.det_submatrix_equiv_self eS
    (K.submatrix ((↑) : S.map e.toEmbedding → ι) ((↑) : S.map e.toEmbedding → ι))
  have hmat : (K.submatrix ((↑) : S.map e.toEmbedding → ι)
      ((↑) : S.map e.toEmbedding → ι)).submatrix eS eS =
      (K.submatrix e e).submatrix ((↑) : S → α) ((↑) : S → α) := by
    ext i j
    rfl
  unfold principalMinor
  rw [hmat] at hdet
  exact hdet

/-- The canonical determinantal law of an arbitrary finite factored real
orthogonal projection. -/
noncomputable def factoredProjectionPMF (B : Matrix ι ρ ℝ) (hB : Bᵀ * B = 1) :
    PMF (Finset ι) :=
  (finFactoredProjectionPMF (toFinProjectionFactor B)
    (toFinProjectionFactor_gram B hB)).map
      (fun S => S.map (finSiteEquiv ι).toEmbedding)

/-- **Generating determinant of the arbitrary-index factored-projection law.** -/
theorem hasProjectionGenerating_factoredProjection
    (B : Matrix ι ρ ℝ) (hB : Bᵀ * B = 1) :
    HasProjectionGenerating (factoredProjectionPMF B hB) (B * Bᵀ) := by
  let e := finSiteEquiv ι
  let C := toFinProjectionFactor B
  have hC : Cᵀ * C = 1 := toFinProjectionFactor_gram B hB
  intro z
  calc
    configurationGenerating (factoredProjectionPMF B hB) z =
        ∑ S : Finset (Fin (Fintype.card ι)),
          finProjectionWeight C S * ∏ i ∈ S, z (e i) := by
      rw [factoredProjectionPMF, configurationGenerating_map]
      apply Finset.sum_congr rfl
      intro S hS
      rw [finFactoredProjectionPMF_apply,
        ENNReal.toReal_ofReal (finProjectionWeight_nonneg C S)]
      simp only [Finset.prod_map]
      rfl
    _ = configurationGenerating (finFactoredProjectionPMF C hC) (z ∘ e) := by
      rw [configurationGenerating_finFactoredProjectionPMF]
      rfl
    _ = (realProjectionTilt (C * Cᵀ) (z ∘ e)).det :=
      hasProjectionGenerating_finFactoredProjection C hC (z ∘ e)
    _ = (realProjectionTilt (B * Bᵀ) z).det := by
      rw [toFinProjectionFactor_mul, realProjectionTilt_submatrix_equiv,
        Matrix.det_submatrix_equiv_self]

/-- All required-site correlations of the arbitrary-index canonical law. -/
theorem pmfMeasureReal_required_factoredProjection
    (B : Matrix ι ρ ℝ) (hB : Bᵀ * B = 1) [MeasurableSpace (Finset ι)]
    [MeasurableSingletonClass (Finset ι)] (A : Finset ι) :
    (factoredProjectionPMF B hB).toMeasure.real {s | A ⊆ s} =
      principalMinor (B * Bᵀ) A :=
  pmfMeasureReal_required_eq_principalMinor
    (hasProjectionGenerating_factoredProjection B hB) A

/-- Exact mass of a configuration of rank cardinality. -/
theorem factoredProjectionPMF_apply_of_card
    (B : Matrix ι ρ ℝ) (hB : Bᵀ * B = 1)
    (S : Finset ι) (hS : S.card = Fintype.card ρ) :
    factoredProjectionPMF B hB S = ENNReal.ofReal (principalMinor (B * Bᵀ) S) := by
  classical
  let e := finSiteEquiv ι
  let C := toFinProjectionFactor B
  let hC : Cᵀ * C = 1 := toFinProjectionFactor_gram B hB
  let T : Finset (Fin (Fintype.card ι)) := S.map e.symm.toEmbedding
  have hST : S = T.map e.toEmbedding := by
    simp [T, Finset.map_map]
  have hcard : T.card = Fintype.card ρ := by
    simpa [T] using hS
  rw [factoredProjectionPMF, PMF.map_apply, tsum_eq_single T]
  · rw [if_pos hST, finFactoredProjectionPMF_apply_of_card C hC T hcard]
    congr 1
    rw [toFinProjectionFactor_mul, principalMinor_submatrix_equiv, hST]
  · intro U hU
    have hne : S ≠ U.map e.toEmbedding := by
      intro heq
      apply hU
      apply (Equiv.finsetCongr e).injective
      exact heq.symm.trans hST
    simp [e, hne]

end LargestTypicalDegrees.Concentration
