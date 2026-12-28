import Mathlib

/-!
# Characters of finite-order complex representations

The main elementary trace identity in this file is that inverting a finite-order
operator conjugates its trace.  The proof uses semisimplicity and the internal
direct sum of eigenspaces, rather than a unitary realization.
-/

noncomputable section

open scoped BigOperators ComplexConjugate
open Polynomial

namespace LargestTypicalDegrees

/-- A finite-order complex endomorphism is semisimple. -/
lemma isSemisimple_of_pow_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f : Module.End ℂ V} {N : ℕ}
    (hN : N ≠ 0) (hf : f ^ N = 1) : f.IsSemisimple := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ)
      (Nat.cast_ne_zero.mpr hN) one_ne_zero).squarefree
  simp [hf]

/-- Powers preserve an eigenspace of the original operator. -/
lemma mapsTo_eigenspace_pow {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) (μ : ℂ) (k : ℕ) :
    Set.MapsTo (f ^ k) (f.eigenspace μ) (f.eigenspace μ) := by
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    simpa using (f.eigenspace μ).zero_mem
  · have heig : f.HasEigenvector μ x :=
      Module.End.hasEigenvector_iff.mpr ⟨hx, hx0⟩
    rw [heig.pow_apply k]
    exact (f.eigenspace μ).smul_mem _ hx

/-- Trace of a power on the eigenspace decomposition of a semisimple operator. -/
lemma trace_pow_eq_sum_eigenspace {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f : Module.End ℂ V} (hss : f.IsSemisimple) (k : ℕ) :
    let hfin : {μ : ℂ | f.eigenspace μ ≠ ⊥}.Finite :=
      Submodule.finite_ne_bot_of_iSupIndep f.eigenspaces_iSupIndep
    LinearMap.trace ℂ V (f ^ k) =
      ∑ μ ∈ hfin.toFinset,
        (Module.finrank ℂ (f.eigenspace μ) : ℂ) * μ ^ k := by
  let hdecomp : DirectSum.IsInternal f.eigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      f.eigenspaces_iSupIndep hss.iSup_eigenspace_eq_top
  let hfin : {μ : ℂ | f.eigenspace μ ≠ ⊥}.Finite :=
    Submodule.finite_ne_bot_of_iSupIndep f.eigenspaces_iSupIndep
  dsimp only
  change LinearMap.trace ℂ V (f ^ k) = ∑ μ ∈ hfin.toFinset, _
  rw [LinearMap.trace_eq_sum_trace_restrict' hdecomp hfin
    (fun μ => mapsTo_eigenspace_pow f μ k)]
  apply Finset.sum_congr rfl
  intro μ _
  have hrestr : (f ^ k).restrict (mapsTo_eigenspace_pow f μ k) =
      μ ^ k • LinearMap.id := by
    rw [← Module.End.pow_restrict k (f.eigenspace_mem_invtSubmodule μ),
      f.restrict_eigenspace, _root_.smul_pow]
    simp [← Module.End.one_eq_id]
  rw [hrestr, LinearMap.map_smul, LinearMap.trace_id]
  change μ ^ k * (Module.finrank ℂ (f.eigenspace μ) : ℂ) = _
  ring

/-- If `f ^ N = 1`, then the trace of `f ^ (N - 1)` is the complex conjugate
of the trace of `f`. -/
theorem trace_pow_pred_eq_conj {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f : Module.End ℂ V} {N : ℕ}
    (hN : N ≠ 0) (hf : f ^ N = 1) :
    LinearMap.trace ℂ V (f ^ (N - 1)) =
      (starRingEnd ℂ) (LinearMap.trace ℂ V f) := by
  have hss := isSemisimple_of_pow_eq_one hN hf
  let hfin : {μ : ℂ | f.eigenspace μ ≠ ⊥}.Finite :=
    Submodule.finite_ne_bot_of_iSupIndep f.eigenspaces_iSupIndep
  rw [trace_pow_eq_sum_eigenspace hss (N - 1)]
  change _ = (starRingEnd ℂ) (LinearMap.trace ℂ V (f ^ 1))
  rw [trace_pow_eq_sum_eigenspace hss 1]
  change _ = (starRingEnd ℂ) (∑ μ ∈ hfin.toFinset, _)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro μ hμ
  have hne : f.eigenspace μ ≠ ⊥ := by
    simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq] using hμ
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have heig : f.HasEigenvector μ x :=
    Module.End.hasEigenvector_iff.mpr ⟨hx, hx0⟩
  have hμpow : μ ^ N = 1 := by
    apply smul_left_injective ℂ hx0
    calc
      μ ^ N • x = (f ^ N) x := (heig.pow_apply N).symm
      _ = x := by rw [hf]; rfl
      _ = (1 : ℂ) • x := (one_smul ℂ x).symm
  have hpred : μ ^ (N - 1) = μ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [pow_sub_one_mul hN, hμpow]
  rw [hpred, Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hμpow hN)]
  simp

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- In a finite-dimensional complex representation of a finite group, the
character at an inverse is the complex conjugate of the original character. -/
theorem fdRep_character_inv {G : Type*} [Group G] [Fintype G]
    (V : FDRep ℂ G) (x : G) :
    V.character x⁻¹ = (starRingEnd ℂ) (V.character x) := by
  have hcard : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  have hx : x ^ Fintype.card G = 1 := pow_card_eq_one
  have hxinv : x⁻¹ = x ^ (Fintype.card G - 1) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [pow_sub_one_mul hcard, hx]
  change LinearMap.trace ℂ V (V.ρ x⁻¹) = _
  rw [hxinv, map_pow]
  apply trace_pow_pred_eq_conj hcard
  rw [← map_pow, pow_card_eq_one, map_one]

/-- Unbundled version of `fdRep_character_inv`. -/
theorem representation_character_inv {G : Type*} {V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (x : G) :
    ρ.character x⁻¹ = (starRingEnd ℂ) (ρ.character x) := by
  exact fdRep_character_inv (FDRep.of ρ) x

/-- Every irreducible or reducible complex character of an ambivalent finite
group is real-valued. -/
theorem fdRep_character_im_eq_zero_of_isConj_inv {G : Type*} [Group G] [Fintype G]
    (V : FDRep ℂ G) {x : G} (hx : IsConj x⁻¹ x) :
    (V.character x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← fdRep_character_inv]
  obtain ⟨z, hz⟩ := isConj_iff.mp hx
  calc
    V.character x⁻¹ = V.character (z * x⁻¹ * z⁻¹) := (V.char_conj x⁻¹ z).symm
    _ = V.character x := congrArg V.character hz

end LargestTypicalDegrees
