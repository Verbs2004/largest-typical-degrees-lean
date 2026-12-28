/-
Determinant expansions used by varying-cardinality determinantal laws.

The main identity expands a determinant with rows chosen from `diagonal r * A`
and `diagonal q` into subset weights times principal minors of `A`.
-/
import ProjectionDeterminantalLaw

open scoped BigOperators Matrix ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees.Concentration

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

/-- The unnormalized Bernoulli weight of a subset, with success weights `r`
and failure weights `q`. -/
noncomputable def subsetWeight (r q : ρ → ℝ) (T : Finset ρ) : ℝ :=
  (∏ i ∈ T, r i) * ∏ i ∈ Tᶜ, q i

lemma sum_subsetWeight (r q : ρ → ℝ) :
    ∑ T : Finset ρ, subsetWeight r q T = ∏ i, (r i + q i) := by
  exact (Fintype.prod_add r q).symm

lemma subsetWeight_nonneg {r q : ρ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hq : ∀ i, 0 ≤ q i) (T : Finset ρ) :
    0 ≤ subsetWeight r q T := by
  exact mul_nonneg (Finset.prod_nonneg fun i _ => hr i)
    (Finset.prod_nonneg fun i _ => hq i)

/-- The product of all row-selection scalars splits into the two factors of
`subsetWeight`. -/
lemma prod_subsetWeight_aux (r q : ρ → ℝ) (T : Finset ρ) :
    (∏ i, if i ∈ T then r i else q i) = subsetWeight r q T := by
  rw [Finset.prod_ite]
  have hT : (Finset.univ.filter fun i => i ∈ T) = T := by ext; simp
  have hTc : (Finset.univ.filter fun i => ¬i ∈ T) = Tᶜ := by ext; simp
  rw [hT, hTc]
  rfl

lemma diagonal_mul_row (A : Matrix ρ ρ ℝ) (r : ρ → ℝ) (i : ρ) :
    (Matrix.diagonal r * A).row i = r i • A.row i := by
  funext j
  simp [Matrix.mul_apply, Matrix.diagonal]

lemma diagonal_row_eq_smul_one_row (q : ρ → ℝ) (i : ρ) :
    (Matrix.diagonal q).row i = q i • (1 : Matrix ρ ρ ℝ).row i := by
  funext j
  by_cases hij : i = j
  · subst i; simp [Matrix.diagonal]
  · simp [Matrix.diagonal, hij]

/-- One mixed-row determinant is a subset weight times a principal minor. -/
lemma det_piecewise_diagonal_mul (A : Matrix ρ ρ ℝ) (r q : ρ → ℝ)
    (T : Finset ρ) :
    (Matrix.of (T.piecewise (Matrix.diagonal r * A).row
      (Matrix.diagonal q).row)).det =
      subsetWeight r q T *
        (A.submatrix ((↑) : T → ρ) ((↑) : T → ρ)).det := by
  let N : Matrix ρ ρ ℝ := Matrix.of (T.piecewise A.row (1 : Matrix ρ ρ ℝ).row)
  let w : ρ → ℝ := fun i => if i ∈ T then r i else q i
  let D := (Matrix.detRowAlternating : (ρ → ℝ) [⋀^ρ]→ₗ[ℝ] ℝ)
  have hmat : Matrix.of (T.piecewise (Matrix.diagonal r * A).row
      (Matrix.diagonal q).row) = fun i => w i • N.row i := by
    ext i j
    by_cases hi : i ∈ T
    · simp [N, w, hi, diagonal_mul_row]
    · by_cases hij : i = j
      · subst j; simp [N, w, hi, Matrix.diagonal]
      · simp [N, w, hi, hij, Matrix.diagonal]
  change (D (Matrix.of (T.piecewise (Matrix.diagonal r * A).row
      (Matrix.diagonal q).row)).row) = _
  rw [show (Matrix.of (T.piecewise (Matrix.diagonal r * A).row
      (Matrix.diagonal q).row)).row = (fun i => w i • N.row i) from
        congrArg Matrix.row hmat]
  rw [D.map_smul_univ w N.row]
  have hN : N.det = (A.submatrix ((↑) : T → ρ) ((↑) : T → ρ)).det := by
    exact Matrix.det_piecewise_one_eq_submatrix_det A T
  change (∏ i, w i) * N.det = _
  rw [hN, show (∏ i, w i) = subsetWeight r q T from prod_subsetWeight_aux r q T]

/-- **Mixed determinant/principal-minor expansion.**  This is the algebraic
identity behind a Bernoulli mixture of projection-determinantal laws. -/
theorem sum_subsetWeight_det_submatrix (A : Matrix ρ ρ ℝ) (r q : ρ → ℝ) :
    ∑ T : Finset ρ, subsetWeight r q T *
      (A.submatrix ((↑) : T → ρ) ((↑) : T → ρ)).det =
      (Matrix.diagonal q + Matrix.diagonal r * A).det := by
  let D := (Matrix.detRowAlternating : (ρ → ℝ) [⋀^ρ]→ₗ[ℝ] ℝ)
  symm
  rw [add_comm]
  change (D ((Matrix.diagonal r * A).row + (Matrix.diagonal q).row)) = _
  rw [D.map_add_univ]
  apply Finset.sum_congr rfl
  intro T hT
  change (Matrix.of (T.piecewise (Matrix.diagonal r * A).row
    (Matrix.diagonal q).row)).det = _
  exact det_piecewise_diagonal_mul A r q T

end LargestTypicalDegrees.Concentration
