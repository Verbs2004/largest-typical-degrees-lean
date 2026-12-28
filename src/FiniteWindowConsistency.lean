/-
Restriction and finite-window consistency of configuration laws determined by a
generating determinant.  This is the compatibility input for an infinite-volume
projective-limit construction; it is not itself an infinite-volume theorem.
-/
import ContractionDeterminantalLaw

open scoped BigOperators Matrix ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Requiring exactly `S` means requiring `S` and avoiding its complement. -/
lemma mixedConfigurationWeight_self_compl (p : PMF (Finset ι)) (S : Finset ι) :
    mixedConfigurationWeight p S Sᶜ = configurationWeight p S := by
  classical
  have hevent (T : Finset ι) : (S ⊆ T ∧ Disjoint T Sᶜ) ↔ T = S := by
    constructor
    · intro h
      apply Finset.Subset.antisymm ?_ h.1
      intro i hiT
      by_contra hiS
      exact Finset.disjoint_left.mp h.2 hiT (Finset.mem_compl.mpr hiS)
    · intro h
      subst T
      exact ⟨Finset.Subset.rfl, disjoint_compl_right⟩
  unfold mixedConfigurationWeight
  rw [Finset.sum_eq_single S]
  · rw [if_pos ((hevent S).mpr rfl)]
  · intro T hT hne
    rw [if_neg]
    intro he
    exact hne ((hevent T).mp he)
  · intro h
    simp at h

/-- **Generating-determinant uniqueness.**  A finite configuration PMF is
uniquely determined by its configuration generating function. -/
theorem eq_of_hasProjectionGenerating {p q : PMF (Finset ι)} {K : Matrix ι ι ℝ}
    (hp : HasProjectionGenerating p K) (hq : HasProjectionGenerating q K) : p = q := by
  classical
  apply PMF.ext
  intro S
  have hpS : configurationWeight p S = (projectionCorrelationMatrix K S Sᶜ).det := by
    rw [← mixedConfigurationWeight_self_compl]
    exact mixedConfigurationWeight_eq_det hp S Sᶜ disjoint_compl_right
  have hqS : configurationWeight q S = (projectionCorrelationMatrix K S Sᶜ).det := by
    rw [← mixedConfigurationWeight_self_compl]
    exact mixedConfigurationWeight_eq_det hq S Sᶜ disjoint_compl_right
  apply (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top S) (q.apply_ne_top S)).mp
  exact hpS.trans hqS.symm

/-- The restriction of a configuration to a subtype window. -/
noncomputable def restrictToWindow (I : Finset ι) (S : Finset ι) : Finset I :=
  S.subtype (fun i => i ∈ I)

/-- Variables on a window, extended by one outside the window. -/
noncomputable def extendWindowVariables (I : Finset ι) (z : I → ℝ) (i : ι) : ℝ :=
  if h : i ∈ I then z ⟨i, h⟩ else 1

lemma extendWindowVariables_mem (I : Finset ι) (z : I → ℝ) (i : I) :
    extendWindowVariables I z i.1 = z i := by
  simp [extendWindowVariables, i.2]

lemma extendWindowVariables_not_mem (I : Finset ι) (z : I → ℝ) {i : ι}
    (hi : i ∉ I) : extendWindowVariables I z i = 1 := by
  simp [extendWindowVariables, hi]

lemma prod_restrictToWindow (I : Finset ι) (S : Finset ι) (z : I → ℝ) :
    (∏ i ∈ restrictToWindow I S, z i) = ∏ i ∈ S, extendWindowVariables I z i := by
  classical
  have hleft : (∏ i ∈ restrictToWindow I S, z i) =
      ∏ i ∈ restrictToWindow I S, extendWindowVariables I z i.1 := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [extendWindowVariables_mem]
  rw [hleft, restrictToWindow, Finset.prod_subtype_eq_prod_filter, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hiI : i ∈ I
  · simp [hiI, extendWindowVariables]
  · simp [hiI, extendWindowVariables]

lemma configurationGenerating_restrictToWindow (p : PMF (Finset ι))
    (I : Finset ι) (z : I → ℝ) :
    configurationGenerating (p.map (restrictToWindow I)) z =
      configurationGenerating p (extendWindowVariables I z) := by
  rw [configurationGenerating_map]
  unfold configurationGenerating
  apply Finset.sum_congr rfl
  intro S hS
  rw [prod_restrictToWindow]
  rfl

/-- A tilted determinant with variables one outside a window is the determinant
of the compressed tilt on that window. -/
lemma det_realProjectionTilt_extendWindowVariables (K : Matrix ι ι ℝ)
    (I : Finset ι) (z : I → ℝ) :
    (realProjectionTilt K (extendWindowVariables I z)).det =
      (realProjectionTilt (K.submatrix Subtype.val Subtype.val) z).det := by
  let M := realProjectionTilt K (extendWindowVariables I z)
  have hrows : Matrix.of (I.piecewise M.row (1 : Matrix ι ι ℝ).row) = M := by
    ext i j
    by_cases hi : i ∈ I
    · simp [hi]
    · simp [M, realProjectionTilt, extendWindowVariables, hi,
        Matrix.mul_apply, Matrix.diagonal, Matrix.one_apply]
  calc
    (realProjectionTilt K (extendWindowVariables I z)).det = M.det := rfl
    _ = (M.submatrix ((↑) : I → ι) ((↑) : I → ι)).det := by
      rw [← Matrix.det_piecewise_one_eq_submatrix_det M I, hrows]
    _ = (realProjectionTilt (K.submatrix Subtype.val Subtype.val) z).det := by
      congr 1
      ext a b
      by_cases hab : a = b
      · subst b
        simp [M, realProjectionTilt, extendWindowVariables, a.2,
          Matrix.mul_apply, Matrix.diagonal, Matrix.one_apply]
      · have hv : a.1 ≠ b.1 := fun hh => hab (Subtype.ext hh)
        simp [M, realProjectionTilt, extendWindowVariables, a.2, hab, hv,
          Matrix.mul_apply, Matrix.diagonal, Matrix.one_apply]

/-- **Restriction formula for generating-determinantal laws.** -/
theorem hasProjectionGenerating_restrictToWindow {p : PMF (Finset ι)}
    {K : Matrix ι ι ℝ} (hgen : HasProjectionGenerating p K) (I : Finset ι) :
    HasProjectionGenerating (p.map (restrictToWindow I))
      (K.submatrix Subtype.val Subtype.val) := by
  intro z
  rw [configurationGenerating_restrictToWindow, hgen,
    det_realProjectionTilt_extendWindowVariables]

/-- Positivity of a compressed contraction and its complement. -/
lemma contraction_submatrix (K : Matrix ι ι ℝ) (hK : K.PosSemidef)
    (hK1 : (1 - K).PosSemidef) (I : Finset ι) :
    (K.submatrix ((↑) : I → ι) ((↑) : I → ι)).PosSemidef ∧
      (1 - K.submatrix ((↑) : I → ι) ((↑) : I → ι)).PosSemidef := by
  constructor
  · exact hK.submatrix _
  · rw [show (1 : Matrix I I ℝ) =
        (1 : Matrix ι ι ℝ).submatrix Subtype.val Subtype.val from
      (Matrix.submatrix_one Subtype.val Subtype.val_injective).symm]
    change ((1 - K).submatrix Subtype.val Subtype.val).PosSemidef
    exact hK1.submatrix _

/-- **Finite-window consistency of the canonical contraction laws.**  The
restriction of the law of `K` is exactly the canonical law of its compression. -/
theorem contractionPMF_restrictToWindow (K : Matrix ι ι ℝ) (hK : K.PosSemidef)
    (hK1 : (1 - K).PosSemidef) (I : Finset ι) :
    (contractionPMF K hK hK1).map (restrictToWindow I) =
      contractionPMF (K.submatrix Subtype.val Subtype.val)
        (contraction_submatrix K hK hK1 I).1 (contraction_submatrix K hK hK1 I).2 := by
  apply eq_of_hasProjectionGenerating
  · exact hasProjectionGenerating_restrictToWindow
      (hasProjectionGenerating_contraction K hK hK1) I
  · exact hasProjectionGenerating_contraction _ _ _

end LargestTypicalDegrees.Concentration
