/-
Transport of generating-determinantal configuration laws along equivalences and
restriction along arbitrary finite embeddings.
-/
import FiniteWindowConsistency

open scoped BigOperators Matrix ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α]

/-- Transport a configuration law along an equivalence of sites. -/
theorem hasProjectionGenerating_equiv {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) {p : PMF (Finset β)} {K : Matrix β β ℝ}
    (hgen : HasProjectionGenerating p K) :
    HasProjectionGenerating (p.map e.finsetCongr.symm) (K.submatrix e e) := by
  classical
  intro z
  let z' : β → ℝ := z ∘ e.symm
  have hprod (S : Finset β) :
      (∏ a ∈ e.finsetCongr.symm S, z a) = ∏ b ∈ S, z' b := by
    change (∏ a ∈ S.map e.symm.toEmbedding, z a) = _
    rw [Finset.prod_map]
    rfl
  have hz : z' ∘ e = z := by
    funext a
    simp [z']
  have htilt := realProjectionTilt_submatrix_equiv K e z'
  rw [hz] at htilt
  calc
    configurationGenerating (p.map e.finsetCongr.symm) z =
        ∑ S : Finset β, configurationWeight p S * ∏ a ∈ e.finsetCongr.symm S, z a :=
      configurationGenerating_map p e.finsetCongr.symm z
    _ = configurationGenerating p z' := by
      unfold configurationGenerating
      apply Finset.sum_congr rfl
      intro S hS
      rw [hprod]
    _ = (realProjectionTilt K z').det := hgen z'
    _ = ((realProjectionTilt K z').submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e _).symm
    _ = (realProjectionTilt (K.submatrix e e) z).det := by rw [← htilt]

/-- The range window of a finite embedding. -/
noncomputable def injectionWindow (e : α ↪ ι) : Finset ι := Finset.univ.map e

/-- Canonical equivalence between an embedding's domain and its range window. -/
noncomputable def injectionWindowEquiv (e : α ↪ ι) : α ≃ injectionWindow e :=
  (Equiv.ofInjective e e.injective).trans
    (Equiv.subtypeEquivRight (fun i => by simp [injectionWindow, Finset.mem_map]))

lemma injectionWindowEquiv_val (e : α ↪ ι) (a : α) :
    ((injectionWindowEquiv e a : injectionWindow e) : ι) = e a := rfl

/-- Pull a configuration back along an embedding. -/
noncomputable def restrictToEmbedding (e : α ↪ ι) (S : Finset ι) : Finset α :=
  S.preimage e e.injective.injOn

lemma restrictToEmbedding_window (e : α ↪ ι) (S : Finset ι) :
    (injectionWindowEquiv e).finsetCongr.symm (restrictToWindow (injectionWindow e) S) =
      restrictToEmbedding e S := by
  ext a
  simp [restrictToWindow, restrictToEmbedding, injectionWindowEquiv_val,
    Equiv.finsetCongr_apply]

/-- **Generating-determinantal restriction along an arbitrary embedding.** -/
theorem hasProjectionGenerating_restrictToEmbedding {p : PMF (Finset ι)}
    {K : Matrix ι ι ℝ} (hgen : HasProjectionGenerating p K) (e : α ↪ ι) :
    HasProjectionGenerating (p.map (restrictToEmbedding e)) (K.submatrix e e) := by
  let E := injectionWindowEquiv e
  have h := hasProjectionGenerating_equiv E
    (hasProjectionGenerating_restrictToWindow hgen (injectionWindow e))
  have hmap : p.map (restrictToEmbedding e) =
      (p.map (restrictToWindow (injectionWindow e))).map E.finsetCongr.symm := by
    rw [PMF.map_comp]
    congr 1
    funext S
    exact (restrictToEmbedding_window e S).symm
  have hkernel : K.submatrix e e =
      (K.submatrix ((↑) : injectionWindow e → ι) ((↑) : injectionWindow e → ι)).submatrix E E := by
    ext a b
    rfl
  rw [hmap, hkernel]
  exact h

lemma contraction_submatrix_embedding (K : Matrix ι ι ℝ) (hK : K.PosSemidef)
    (hK1 : (1 - K).PosSemidef) (e : α ↪ ι) :
    (K.submatrix e e).PosSemidef ∧ (1 - K.submatrix e e).PosSemidef := by
  constructor
  · exact hK.submatrix e
  · rw [show (1 : Matrix α α ℝ) = (1 : Matrix ι ι ℝ).submatrix e e from
      (Matrix.submatrix_one e e.injective).symm]
    change ((1 - K).submatrix e e).PosSemidef
    exact hK1.submatrix e

/-- **Finite-window consistency along arbitrary embeddings.** -/
theorem contractionPMF_restrictToEmbedding (K : Matrix ι ι ℝ) (hK : K.PosSemidef)
    (hK1 : (1 - K).PosSemidef) (e : α ↪ ι) :
    (contractionPMF K hK hK1).map (restrictToEmbedding e) =
      contractionPMF (K.submatrix e e) (contraction_submatrix_embedding K hK hK1 e).1
        (contraction_submatrix_embedding K hK hK1 e).2 := by
  apply eq_of_hasProjectionGenerating
  · exact hasProjectionGenerating_restrictToEmbedding
      (hasProjectionGenerating_contraction K hK hK1) e
  · exact hasProjectionGenerating_contraction _ _ _

end LargestTypicalDegrees.Concentration
