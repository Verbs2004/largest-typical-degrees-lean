import BooWindowDeterminant
import RectangularSkewMinor
import FiniteWindowEmbedding

/-!
# BOO's finite `L`-ensembles

Sign-splitting a finite site window identifies every BOO principal minor with
an off-diagonal real skew block determinant.  This proves the minor
nonnegativity needed by the finite `L`-ensemble constructor.  The Schur
complement gives positivity of its partition function.
-/

noncomputable section

open scoped BigOperators Matrix ENNReal Topology
open Finset Filter MeasureTheory

namespace LargestTypicalDegrees

open Concentration

/-- Nonnegative sites in a finite BOO window. -/
abbrev booNonnegativeSites (F : Finset ℤ) := {i : F // 0 ≤ i.1}

/-- Negative sites in a finite BOO window. -/
abbrev booNegativeSites (F : Finset ℤ) := {i : F // ¬ 0 ≤ i.1}

/-- The sign decomposition of a finite BOO window. -/
def booSignSplit (F : Finset ℤ) : booNonnegativeSites F ⊕ booNegativeSites F ≃ F :=
  Equiv.sumCompl (fun i : F => 0 ≤ i.1)

/-- The positive-row/negative-column cross block of BOO's `L` kernel. -/
noncomputable def booWindowCross (t : ℝ) (F : Finset ℤ) :
    Matrix (booNonnegativeSites F) (booNegativeSites F) ℝ :=
  fun i j => booLSite t i.1.1 j.1.1

/-- BOO's windowed `L` kernel in sign-block form. -/
theorem booLWindow_submatrix_signSplit (t : ℝ) (F : Finset ℤ) :
    (booLWindow t F).submatrix (booSignSplit F) (booSignSplit F) =
      Matrix.fromBlocks 0 (booWindowCross t F) (-(booWindowCross t F)ᵀ) 0 := by
  ext (i | i) (j | j)
  · change booLSite t i.1.1 j.1.1 = 0
    simp [booLSite, i.2, j.2, not_lt_of_ge j.2]
  · rfl
  · change booLSite t i.1.1 j.1.1 = -booLSite t j.1.1 i.1.1
    exact booLSite_skew _ _ _
  · change booLSite t i.1.1 j.1.1 = 0
    simp [booLSite, i.2, j.2]

/-- Every principal BOO site minor is nonnegative. -/
theorem principalMinor_booLSite_nonneg (t : ℝ) (S : Finset ℤ) :
    0 ≤ principalMinor (booLSiteMatrix t) S := by
  have hre := booLWindow_submatrix_signSplit t S
  change 0 ≤ (booLWindow t S).det
  rw [← Matrix.det_submatrix_equiv_self (booSignSplit S) (booLWindow t S), hre]
  exact det_offdiag_skew_nonneg (booWindowCross t S)

/-- A BOO principal minor with unequal numbers of nonnegative and negative
sites vanishes. -/
theorem principalMinor_booLSite_eq_zero_of_card_ne (t : ℝ) (S : Finset ℤ)
    (h : Fintype.card (booNonnegativeSites S) ≠ Fintype.card (booNegativeSites S)) :
    principalMinor (booLSiteMatrix t) S = 0 := by
  have hre := booLWindow_submatrix_signSplit t S
  change (booLWindow t S).det = 0
  rw [← Matrix.det_submatrix_equiv_self (booSignSplit S) (booLWindow t S), hre]
  exact det_offdiag_skew_eq_zero_of_card_ne (booWindowCross t S) h

/-- The sign-block form of `1 + L`. -/
theorem one_add_booLWindow_submatrix_signSplit (t : ℝ) (F : Finset ℤ) :
    (1 + booLWindow t F).submatrix (booSignSplit F) (booSignSplit F) =
      Matrix.fromBlocks 1 (booWindowCross t F) (-(booWindowCross t F)ᵀ) 1 := by
  calc
    (1 + booLWindow t F).submatrix (booSignSplit F) (booSignSplit F) =
        (1 : Matrix F F ℝ).submatrix (booSignSplit F) (booSignSplit F) +
          (booLWindow t F).submatrix (booSignSplit F) (booSignSplit F) := rfl
    _ = 1 + Matrix.fromBlocks 0 (booWindowCross t F) (-(booWindowCross t F)ᵀ) 0 := by
      rw [Matrix.submatrix_one _ (booSignSplit F).injective, booLWindow_submatrix_signSplit]
    _ = Matrix.fromBlocks 1 (booWindowCross t F) (-(booWindowCross t F)ᵀ) 1 := by
      ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Matrix.one_apply]

/-- Positive-definiteness gives strict positivity of every finite BOO
partition function. -/
theorem det_one_add_booLWindow_pos (t : ℝ) (F : Finset ℤ) :
    0 < (1 + booLWindow t F).det := by
  rw [← Matrix.det_submatrix_equiv_self (booSignSplit F) (1 + booLWindow t F),
    one_add_booLWindow_submatrix_signSplit, Matrix.det_fromBlocks_one₂₂]
  have hP : (1 + booWindowCross t F * (booWindowCross t F)ᵀ).PosDef :=
    Matrix.PosDef.one.add_posSemidef
      (Matrix.posSemidef_self_mul_conjTranspose (booWindowCross t F))
  simpa only [Matrix.mul_neg, sub_neg_eq_add] using hP.det_pos

/-- Principal minors transport along an arbitrary site embedding. -/
lemma principalMinor_submatrix_embedding {α β : Type*} [DecidableEq α] [DecidableEq β]
    (K : Matrix β β ℝ) (e : α ↪ β) (S : Finset α) :
    principalMinor (K.submatrix e e) S = principalMinor K (S.map e) := by
  let f : S → S.map e := fun x => ⟨e x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply e.injective
      exact congrArg Subtype.val hab
    · intro y
      obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let eS : S ≃ S.map e := Equiv.ofBijective f hf
  have hdet := Matrix.det_submatrix_equiv_self eS
    (K.submatrix ((↑) : S.map e → β) ((↑) : S.map e → β))
  have hmat : (K.submatrix ((↑) : S.map e → β) ((↑) : S.map e → β)).submatrix eS eS =
      (K.submatrix e e).submatrix ((↑) : S → α) ((↑) : S → α) := by
    ext i j
    rfl
  unfold principalMinor
  rw [hmat] at hdet
  exact hdet

/-- Every minor of a windowed BOO matrix is a global BOO site minor. -/
lemma principalMinor_booLWindow_eq_global (t : ℝ) (F : Finset ℤ) (S : Finset F) :
    principalMinor (booLWindow t F) S =
      principalMinor (booLSiteMatrix t) (S.map (Function.Embedding.subtype _)) := by
  exact principalMinor_submatrix_embedding (booLSiteMatrix t)
    (Function.Embedding.subtype _) S

/-- Nonnegativity of every minor of a finite BOO window. -/
lemma principalMinor_booLWindow_nonneg (t : ℝ) (F : Finset ℤ) (S : Finset F) :
    0 ≤ principalMinor (booLWindow t F) S := by
  rw [principalMinor_booLWindow_eq_global]
  exact principalMinor_booLSite_nonneg t _

/-- The actual finite BOO `L`-ensemble. -/
noncomputable def booFiniteLEnsemble (t : ℝ) (F : Finset ℤ) : PMF (Finset F) :=
  lEnsemblePMF (booLWindow t F) (principalMinor_booLWindow_nonneg t F)
    (det_one_add_booLWindow_pos t F)

@[simp] theorem booFiniteLEnsemble_apply (t : ℝ) (F : Finset ℤ) (S : Finset F) :
    booFiniteLEnsemble t F S = ENNReal.ofReal (lEnsembleRealWeight (booLWindow t F) S) := rfl

/-- Its bilateral resolvent is the generating kernel. -/
theorem hasProjectionGenerating_booFiniteLEnsemble (t : ℝ) (F : Finset ℤ) :
    HasProjectionGenerating (booFiniteLEnsemble t F) (booFiniteResolvent t F) :=
  hasProjectionGenerating_lEnsemble _ _ _

/-- Restriction of a finite BOO `L`-ensemble to a smaller embedded window. -/
theorem hasProjectionGenerating_booFiniteLEnsemble_restrict
    (t : ℝ) {I F : Finset ℤ} (hIF : I ⊆ F) :
    HasProjectionGenerating
      ((booFiniteLEnsemble t F).map
        (restrictToEmbedding (booWindowEmbedding hIF)))
      ((booFiniteResolvent t F).submatrix
        (booWindowEmbedding hIF) (booWindowEmbedding hIF)) :=
  hasProjectionGenerating_restrictToEmbedding
    (hasProjectionGenerating_booFiniteLEnsemble t F) (booWindowEmbedding hIF)

/-- Fixed-window form of the finite `L`-ensemble generating identity. -/
theorem hasProjectionGenerating_booFiniteLEnsemble_window (t : ℝ) (I F : Finset ℤ) :
    HasProjectionGenerating
      ((booFiniteLEnsemble t (F ∪ I)).map
        (restrictToEmbedding (booWindowEmbedding (Finset.subset_union_right : I ⊆ F ∪ I))))
      (booFiniteWindowKernel t I F) :=
  hasProjectionGenerating_booFiniteLEnsemble_restrict t Finset.subset_union_right

end LargestTypicalDegrees
