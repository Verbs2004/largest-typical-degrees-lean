/-
Entrywise Hilbert--Schmidt energies for the Bessel commutator.

The proofs use only coordinate Parseval and absolutely summable rearrangements;
no infinite-dimensional trace theorem is used.
-/
import BesselProjectionOperator
import BesselFinitePerturbation
import BesselWeightedAsymptotic
import BesselLagLogSummable
import Mathlib.Tactic.NoncommRing

set_option maxHeartbeats 1000000

open scoped BigOperators Topology Nat Real Complex lp ENNReal
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- The standard coordinate vector in bilateral complex `ℓ²`. -/
noncomputable def lpCoord (j : ℤ) : ℓ²(ℤ, ℂ) := lp.single 2 j (1 : ℂ)

@[simp] theorem lpCoord_apply (j i : ℤ) : lpCoord j i = if i = j then 1 else 0 := by
  simp [lpCoord, lp.single_apply, Pi.single_apply, eq_comm]

lemma lp_norm_sq_eq_tsum (f : ℓ²(ℤ, ℂ)) :
    ‖f‖ ^ 2 = ∑' i : ℤ, ‖f i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2)
    (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h

lemma lp_summable_norm_sq (f : ℓ²(ℤ, ℂ)) : Summable (fun i : ℤ => ‖f i‖ ^ 2) := by
  have h := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

lemma lp_inner_coord_left (i : ℤ) (f : ℓ²(ℤ, ℂ)) :
    inner ℂ (lpCoord i) f = f i := by
  rw [lpCoord, lp.inner_single_left]
  simp [RCLike.inner_apply]

lemma lp_inner_coord_right (i : ℤ) (f : ℓ²(ℤ, ℂ)) :
    inner ℂ f (lpCoord i) = (starRingEnd ℂ) (f i) := by
  rw [lpCoord, lp.inner_single_right]
  simp [RCLike.inner_apply]

/-- Parseval for the entries obtained after a unitary change of input basis. -/
lemma lp_entry_parseval (A : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ))
    (U : ℓ²(ℤ, ℂ) ≃ₗᵢ[ℂ] ℓ²(ℤ, ℂ)) (i : ℤ) :
    Summable (fun j : ℤ => ‖A (U (lpCoord j)) i‖ ^ 2) ∧
      (∑' j : ℤ, ‖A (U (lpCoord j)) i‖ ^ 2) =
        ‖ContinuousLinearMap.adjoint A (lpCoord i)‖ ^ 2 := by
  let UC : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
    U.toContinuousLinearEquiv.toContinuousLinearMap
  let x : ℓ²(ℤ, ℂ) :=
    ContinuousLinearMap.adjoint UC (ContinuousLinearMap.adjoint A (lpCoord i))
  have hterm (j : ℤ) : ‖A (U (lpCoord j)) i‖ ^ 2 = ‖x j‖ ^ 2 := by
    have he : A (U (lpCoord j)) i = inner ℂ x (lpCoord j) := by
      rw [← lp_inner_coord_left]
      change inner ℂ (lpCoord i) (A (U (lpCoord j))) = _
      rw [← ContinuousLinearMap.adjoint_inner_left A]
      change inner ℂ (ContinuousLinearMap.adjoint A (lpCoord i)) (UC (lpCoord j)) = _
      rw [← ContinuousLinearMap.adjoint_inner_left UC]
    rw [he, lp_inner_coord_right, RCLike.norm_conj]
  have hxnorm : ‖x‖ = ‖ContinuousLinearMap.adjoint A (lpCoord i)‖ := by
    dsimp [x, UC]
    rw [U.adjoint_eq_symm]
    exact U.symm.norm_map _
  constructor
  · apply (lp_summable_norm_sq x).congr
    intro j
    exact (hterm j).symm
  · calc
      (∑' j : ℤ, ‖A (U (lpCoord j)) i‖ ^ 2) = ∑' j : ℤ, ‖x j‖ ^ 2 :=
        tsum_congr hterm
      _ = ‖x‖ ^ 2 := (lp_norm_sq_eq_tsum x).symm
      _ = _ := by rw [hxnorm]

/-- Summability and total-value invariance of entrywise energy under unitary
conjugation.  The hypothesis is the finite energy in the conjugated basis. -/
lemma summable_entrySq_of_unitary_conjugate
    (A B : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ))
    (U V : ℓ²(ℤ, ℂ) ≃ₗᵢ[ℂ] ℓ²(ℤ, ℂ))
    (hconj : ∀ f, B f = V (A (U f)))
    (hB : Summable (fun p : ℤ × ℤ => ‖B (lpCoord p.2) p.1‖ ^ 2)) :
    Summable (fun p : ℤ × ℤ => ‖A (lpCoord p.2) p.1‖ ^ 2) ∧
      (∑' p : ℤ × ℤ, ‖A (lpCoord p.2) p.1‖ ^ 2) =
        ∑' p : ℤ × ℤ, ‖B (lpCoord p.2) p.1‖ ^ 2 := by
  let E : ℤ × ℤ → ℝ := fun p => ‖A (U (lpCoord p.2)) p.1‖ ^ 2
  have hEs : Summable (fun p : ℤ × ℤ => E p.swap) := by
    apply (summable_prod_of_nonneg (fun p => sq_nonneg _)).2
    constructor
    · intro j
      exact lp_summable_norm_sq (A (U (lpCoord j)))
    · have hcols : Summable (fun j : ℤ => ∑' i : ℤ, ‖B (lpCoord j) i‖ ^ 2) := by
        simpa only [Prod.swap_prod_mk] using hB.prod_symm.prod
      apply hcols.congr
      intro j
      symm
      change (∑' i : ℤ, ‖A (U (lpCoord j)) i‖ ^ 2) = _
      calc
        (∑' i : ℤ, ‖A (U (lpCoord j)) i‖ ^ 2) = ‖A (U (lpCoord j))‖ ^ 2 :=
          (lp_norm_sq_eq_tsum _).symm
        _ = ‖B (lpCoord j)‖ ^ 2 := by rw [hconj, V.norm_map]
        _ = ∑' i : ℤ, ‖B (lpCoord j) i‖ ^ 2 := lp_norm_sq_eq_tsum _
  have hE : Summable E := by
    simpa only [Prod.swap_swap] using hEs.prod_symm
  have houter : Summable (fun i : ℤ =>
      ‖ContinuousLinearMap.adjoint A (lpCoord i)‖ ^ 2) := by
    apply hE.prod.congr
    intro i
    exact (lp_entry_parseval A U i).2
  have hrows (i : ℤ) : Summable (fun j : ℤ => ‖A (lpCoord j) i‖ ^ 2) := by
    have h := (lp_entry_parseval A (LinearIsometryEquiv.refl ℂ _) i).1
    simpa using h
  have hrowsum (i : ℤ) : (∑' j : ℤ, ‖A (lpCoord j) i‖ ^ 2) =
      ‖ContinuousLinearMap.adjoint A (lpCoord i)‖ ^ 2 := by
    have h := (lp_entry_parseval A (LinearIsometryEquiv.refl ℂ _) i).2
    simpa using h
  have hA : Summable (fun p : ℤ × ℤ => ‖A (lpCoord p.2) p.1‖ ^ 2) := by
    apply (summable_prod_of_nonneg (fun p => sq_nonneg _)).2
    exact ⟨hrows, houter.congr (fun i => (hrowsum i).symm)⟩
  refine ⟨hA, ?_⟩
  calc
    (∑' p : ℤ × ℤ, ‖A (lpCoord p.2) p.1‖ ^ 2) =
        ∑' i : ℤ, ∑' j : ℤ, ‖A (lpCoord j) i‖ ^ 2 := hA.tsum_prod
    _ = ∑' i : ℤ, ‖ContinuousLinearMap.adjoint A (lpCoord i)‖ ^ 2 :=
      tsum_congr hrowsum
    _ = ∑' i : ℤ, ∑' j : ℤ, E (i, j) := by
      apply tsum_congr
      intro i
      exact (lp_entry_parseval A U i).2.symm
    _ = ∑' p : ℤ × ℤ, E p := hE.tsum_prod.symm
    _ = ∑' p : ℤ × ℤ, E p.swap := (Equiv.prodComm ℤ ℤ).tsum_eq E |>.symm
    _ = ∑' j : ℤ, ∑' i : ℤ, E (i, j) := hEs.tsum_prod
    _ = ∑' j : ℤ, ‖B (lpCoord j)‖ ^ 2 := by
      apply tsum_congr
      intro j
      change (∑' i : ℤ, ‖A (U (lpCoord j)) i‖ ^ 2) = _
      calc
        (∑' i : ℤ, ‖A (U (lpCoord j)) i‖ ^ 2) = ‖A (U (lpCoord j))‖ ^ 2 :=
          (lp_norm_sq_eq_tsum _).symm
        _ = ‖B (lpCoord j)‖ ^ 2 := by rw [hconj, V.norm_map]
    _ = ∑' j : ℤ, ∑' i : ℤ, ‖B (lpCoord j) i‖ ^ 2 :=
      tsum_congr (fun j => lp_norm_sq_eq_tsum (B (lpCoord j)))
    _ = ∑' p : ℤ × ℤ, ‖B (lpCoord p.1) p.2‖ ^ 2 := by
      simpa only [Prod.fst_swap, Prod.snd_swap] using hB.prod_symm.tsum_prod.symm
    _ = ∑' p : ℤ × ℤ, ‖B (lpCoord p.2) p.1‖ ^ 2 :=
      (Equiv.prodComm ℤ ℤ).tsum_eq (fun p : ℤ × ℤ => ‖B (lpCoord p.2) p.1‖ ^ 2)

end LargestTypicalDegrees
