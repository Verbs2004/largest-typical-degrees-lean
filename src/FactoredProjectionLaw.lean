/-
The canonical fixed-cardinality determinantal law of a factored finite real
orthogonal projection.  Cauchy--Binet expands its generating determinant and
also proves normalization.
-/
import ProjectionDeterminantalLaw
import CauchyBinet

open scoped BigOperators Matrix ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration

variable {n r : ℕ}

/-- The square matrix obtained by enumerating an `r`-element subset of
`Fin n` and selecting those rows of `B`. -/
noncomputable def finRowMinor (B : Matrix (Fin n) (Fin r) ℝ)
    (S : Finset (Fin n)) (hS : S.card = r) : Matrix (Fin r) (Fin r) ℝ :=
  B.submatrix (fun i : Fin r => (S.orderIsoOfFin hS i : Fin n)) id

/-- The candidate exact-configuration weight: squared selected-row minor in
cardinality `r`, and zero in every other cardinality. -/
noncomputable def finProjectionWeight (B : Matrix (Fin n) (Fin r) ℝ)
    (S : Finset (Fin n)) : ℝ :=
  if hS : S.card = r then (finRowMinor B S hS).det ^ 2 else 0

lemma finProjectionWeight_nonneg (B : Matrix (Fin n) (Fin r) ℝ)
    (S : Finset (Fin n)) : 0 ≤ finProjectionWeight B S := by
  unfold finProjectionWeight
  split_ifs with hS
  · exact sq_nonneg _
  · exact le_rfl

/-- The monomial attached to the canonical subset enumeration. -/
lemma prod_orderIsoOfFin (S : Finset (Fin n)) (hS : S.card = r) (z : Fin n → ℝ) :
    (∏ i : Fin r, z (S.orderIsoOfFin hS i : Fin n)) = ∏ i ∈ S, z i := by
  calc
    _ = ∏ x : S, z x :=
      Equiv.prod_comp (S.orderIsoOfFin hS).toEquiv (fun x : S => z x)
    _ = _ := Finset.prod_coe_sort S z

/-- One Cauchy--Binet summand for a factored projection tilt. -/
lemma cauchyBinet_factor_term (B : Matrix (Fin n) (Fin r) ℝ)
    (S : Finset (Fin n)) (hS : S.card = r) (z : Fin n → ℝ) :
    (((Bᵀ * Matrix.diagonal z).submatrix id
        (fun i : Fin r => (S.orderIsoOfFin hS i : Fin n))).det *
      (finRowMinor B S hS).det) =
      (finRowMinor B S hS).det ^ 2 * ∏ i ∈ S, z i := by
  let C := finRowMinor B S hS
  have hmat : (Bᵀ * Matrix.diagonal z).submatrix id
      (fun i : Fin r => (S.orderIsoOfFin hS i : Fin n)) =
      Cᵀ * Matrix.diagonal (fun i : Fin r =>
        z (S.orderIsoOfFin hS i : Fin n)) := by
    ext i j
    simp [C, finRowMinor, Matrix.mul_apply, Matrix.diagonal]
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    prod_orderIsoOfFin S hS z]
  dsimp [C]
  ring

/-- **Cauchy--Binet expansion of a factored projection generating determinant.** -/
theorem det_factor_diagonal_eq_sum (B : Matrix (Fin n) (Fin r) ℝ)
    (z : Fin n → ℝ) :
    (Bᵀ * Matrix.diagonal z * B).det =
      ∑ S : Finset (Fin n), finProjectionWeight B S * ∏ i ∈ S, z i := by
  rw [Matrix.det_mul_eq_sum_det_submatrix]
  calc
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
      if hS : S.card = r then
        (((Bᵀ * Matrix.diagonal z).submatrix id
          (fun i : Fin r => (S.orderIsoOfFin hS i : Fin n))).det *
          (B.submatrix (fun i : Fin r => (S.orderIsoOfFin hS i : Fin n)) id).det)
      else 0) =
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard r,
          finProjectionWeight B S * ∏ i ∈ S, z i := by
      apply Finset.sum_congr rfl
      intro S hSmem
      have hS : S.card = r := (Finset.mem_powersetCard.mp hSmem).2
      rw [dif_pos hS]
      simpa only [finProjectionWeight, dif_pos hS, finRowMinor] using
        cauchyBinet_factor_term B S hS z
    _ = _ := by
      apply Finset.sum_subset (by
        intro S hS
        exact Finset.mem_univ S)
      intro S hsuniv hsnot
      have hS : S.card ≠ r := by
        intro h
        exact hsnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩)
      simp [finProjectionWeight, hS]

/-- Normalization is the `z = 1` case of the generating expansion. -/
lemma sum_finProjectionWeight (B : Matrix (Fin n) (Fin r) ℝ)
    (hB : Bᵀ * B = 1) :
    ∑ S : Finset (Fin n), finProjectionWeight B S = 1 := by
  have h := det_factor_diagonal_eq_sum B (fun _ => 1)
  simp only [Matrix.diagonal_one, Matrix.mul_one, hB, Matrix.det_one,
    Finset.prod_const_one, mul_one] at h
  exact h.symm

/-- The canonical determinantal projection law on `r`-subsets. -/
noncomputable def finFactoredProjectionPMF (B : Matrix (Fin n) (Fin r) ℝ)
    (hB : Bᵀ * B = 1) : PMF (Finset (Fin n)) :=
  PMF.ofFintype (fun S => ENNReal.ofReal (finProjectionWeight B S)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun S _ => finProjectionWeight_nonneg B S), sum_finProjectionWeight B hB]
    norm_num)

@[simp] lemma finFactoredProjectionPMF_apply
    (B : Matrix (Fin n) (Fin r) ℝ) (hB : Bᵀ * B = 1)
    (S : Finset (Fin n)) :
    finFactoredProjectionPMF B hB S =
      ENNReal.ofReal (finProjectionWeight B S) := rfl

lemma configurationGenerating_finFactoredProjectionPMF
    (B : Matrix (Fin n) (Fin r) ℝ) (hB : Bᵀ * B = 1)
    (z : Fin n → ℝ) :
    configurationGenerating (finFactoredProjectionPMF B hB) z =
      ∑ S : Finset (Fin n), finProjectionWeight B S * ∏ i ∈ S, z i := by
  unfold configurationGenerating
  apply Finset.sum_congr rfl
  intro S hS
  simp [configurationWeight, finFactoredProjectionPMF,
    ENNReal.toReal_ofReal (finProjectionWeight_nonneg B S)]

/-- **The canonical factored-projection law has the projection generating
function.** -/
theorem hasProjectionGenerating_finFactoredProjection
    (B : Matrix (Fin n) (Fin r) ℝ) (hB : Bᵀ * B = 1) :
    HasProjectionGenerating (finFactoredProjectionPMF B hB) (B * Bᵀ) := by
  intro z
  rw [configurationGenerating_finFactoredProjectionPMF,
    det_realProjectionTilt_factor B hB z, det_factor_diagonal_eq_sum B z]

/-- All finite-site correlations of the canonical factored-projection law. -/
theorem pmfMeasureReal_required_finFactoredProjection
    (B : Matrix (Fin n) (Fin r) ℝ) (hB : Bᵀ * B = 1)
    [MeasurableSpace (Finset (Fin n))] [MeasurableSingletonClass (Finset (Fin n))]
    (A : Finset (Fin n)) :
    (finFactoredProjectionPMF B hB).toMeasure.real {s | A ⊆ s} =
      principalMinor (B * Bᵀ) A :=
  pmfMeasureReal_required_eq_principalMinor
    (hasProjectionGenerating_finFactoredProjection B hB) A

/-- The squared canonical row minor is exactly the principal minor of the
projection. -/
lemma principalMinor_factor_eq_finProjectionWeight
    (B : Matrix (Fin n) (Fin r) ℝ) (S : Finset (Fin n)) (hS : S.card = r) :
    principalMinor (B * Bᵀ) S = finProjectionWeight B S := by
  let e := (S.orderIsoOfFin hS).toEquiv
  let C := finRowMinor B S hS
  have hmat : (((B * Bᵀ).submatrix ((↑) : S → Fin n) ((↑) : S → Fin n)).submatrix
      e e) = C * Cᵀ := by
    ext i j
    simp [C, finRowMinor, e, Matrix.mul_apply]
  have hdet := Matrix.det_submatrix_equiv_self e
    ((B * Bᵀ).submatrix ((↑) : S → Fin n) ((↑) : S → Fin n))
  rw [hmat, Matrix.det_mul, Matrix.det_transpose] at hdet
  unfold principalMinor
  rw [finProjectionWeight, dif_pos hS]
  simpa only [pow_two] using hdet.symm

@[simp] lemma finFactoredProjectionPMF_apply_of_card
    (B : Matrix (Fin n) (Fin r) ℝ) (hB : Bᵀ * B = 1)
    (S : Finset (Fin n)) (hS : S.card = r) :
    finFactoredProjectionPMF B hB S =
      ENNReal.ofReal (principalMinor (B * Bᵀ) S) := by
  rw [finFactoredProjectionPMF_apply,
    principalMinor_factor_eq_finProjectionWeight B S hS]

lemma finFactoredProjectionPMF_apply_of_card_ne
    (B : Matrix (Fin n) (Fin r) ℝ) (hB : Bᵀ * B = 1)
    (S : Finset (Fin n)) (hS : S.card ≠ r) :
    finFactoredProjectionPMF B hB S = 0 := by
  simp [finFactoredProjectionPMF_apply, finProjectionWeight, hS]

end LargestTypicalDegrees.Concentration
