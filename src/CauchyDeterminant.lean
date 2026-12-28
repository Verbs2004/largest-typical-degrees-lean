/-
The Cauchy determinant and its last-row/last-column recurrence.
-/
import FrobeniusUpdate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped BigOperators Matrix
open Finset

namespace LargestTypicalDegrees

variable {K : Type*} [Field K]

/-- The square Cauchy matrix. -/
def cauchyMatrix {n : ℕ} (x y : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun i j => 1 / (x i + y j)

/-- Product of all denominators of a Cauchy matrix. -/
def cauchyDenominator {n : ℕ} (x y : Fin n → K) : K :=
  ∏ i : Fin n, ∏ j : Fin n, (x i + y j)

private lemma pairRow_last {n : ℕ} (x : Fin (n + 1) → K) :
    pairRow x (Fin.last n) = 1 := by
  unfold pairRow
  have hempty : (Finset.univ.filter (fun j : Fin (n + 1) => Fin.last n < j)) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    exact not_lt_of_ge (Fin.le_last j)
  rw [hempty, Finset.prod_empty]

private lemma pairRow_castSucc {n : ℕ} (x : Fin (n + 1) → K) (i : Fin n) :
    pairRow x i.castSucc = pairRow (x ∘ Fin.castSucc) i * (x i.castSucc - x (Fin.last n)) := by
  unfold pairRow
  rw [Finset.prod_filter, Finset.prod_filter]
  rw [Fin.prod_univ_castSucc (fun j : Fin (n + 1) =>
    if i.castSucc < j then x i.castSucc - x j else 1)]
  simp only [Fin.castSucc_lt_last, if_true, Fin.castSucc_lt_castSucc_iff,
    Function.comp_apply]

/-- Vandermonde recurrence obtained by deleting the last coordinate. -/
theorem pairProduct_castSucc {n : ℕ} (x : Fin (n + 1) → K) :
    pairProduct x = pairProduct (x ∘ Fin.castSucc) *
      ∏ i : Fin n, (x i.castSucc - x (Fin.last n)) := by
  rw [pairProduct, Fin.prod_univ_castSucc]
  change (∏ i : Fin n, pairRow x i.castSucc) * pairRow x (Fin.last n) = _
  rw [pairRow_last, mul_one]
  simp_rw [pairRow_castSucc]
  rw [Finset.prod_mul_distrib]
  rfl

private lemma cauchyRow_castSucc {n : ℕ} (x y : Fin (n + 1) → K) (i : Fin n) :
    (∏ j : Fin (n + 1), (x i.castSucc + y j)) =
      (∏ j : Fin n, (x i.castSucc + y j.castSucc)) * (x i.castSucc + y (Fin.last n)) :=
  Fin.prod_univ_castSucc _

private lemma cauchyRow_last {n : ℕ} (x y : Fin (n + 1) → K) :
    (∏ j : Fin (n + 1), (x (Fin.last n) + y j)) =
      (∏ j : Fin n, (x (Fin.last n) + y j.castSucc)) * (x (Fin.last n) + y (Fin.last n)) :=
  Fin.prod_univ_castSucc _

/-- Denominator recurrence obtained by deleting the last row and column. -/
theorem cauchyDenominator_castSucc {n : ℕ} (x y : Fin (n + 1) → K) :
    cauchyDenominator x y = cauchyDenominator (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) *
      (∏ i : Fin n, (x i.castSucc + y (Fin.last n))) *
      (∏ j : Fin n, (x (Fin.last n) + y j.castSucc)) *
      (x (Fin.last n) + y (Fin.last n)) := by
  unfold cauchyDenominator
  rw [Fin.prod_univ_castSucc]
  simp_rw [cauchyRow_castSucc]
  rw [cauchyRow_last, Finset.prod_mul_distrib]
  simp only [Function.comp_apply]
  ring

/-- The Cauchy determinant after deleting the last row and column. -/
theorem det_cauchyMatrix_castSucc {n : ℕ} (x y : Fin (n + 1) → K)
    (hxy : ∀ i j, x i + y j ≠ 0) :
    (cauchyMatrix x y).det =
      (∏ i : Fin n, (x (Fin.last n) - x i.castSucc)) *
      (∏ j : Fin n, 1 / (x (Fin.last n) + y j.castSucc)) *
      (1 / (x (Fin.last n) + y (Fin.last n))) *
      (∏ i : Fin n, 1 / (x i.castSucc + y (Fin.last n))) *
      (∏ j : Fin n, (y (Fin.last n) - y j.castSucc)) *
      (cauchyMatrix (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)).det := by
  let l := Fin.last n
  let C := cauchyMatrix x y
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) K := fun i j =>
    if i = l then C i j else C i j - C l j
  let B₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K := fun i j =>
    if i = l then 1 else C i j
  let W : Matrix (Fin (n + 1)) (Fin (n + 1)) K := fun i j =>
    if i = l then (if j = l then 1 else 0)
    else if j = l then B₁ i j else B₁ i j - B₁ i l
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) K := fun i j =>
    if i = l then (if j = l then 1 else 0) else if j = l then 1 else B₁ i j
  let u : Fin (n + 1) → K := fun i => if i = l then 1 else x l - x i
  let v : Fin (n + 1) → K := fun j => 1 / (x l + y j)
  let r : Fin (n + 1) → K := fun i => if i = l then 1 else 1 / (x i + y l)
  let s : Fin (n + 1) → K := fun j => if j = l then 1 else y l - y j
  have hCB : C.det = B.det := by
    let c : Fin (n + 1) → K := fun i => if i = l then 0 else 1
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const c l (by simp [c])
    intro i j
    by_cases hi : i = l
    · subst i
      simp [B, c]
    · simp [B, c, hi]
  have hB : B = Matrix.of (fun i j => u i * (v j * B₁ i j)) := by
    ext i j
    by_cases hi : i = l
    · subst i
      simp [B, B₁, u, v, C, cauchyMatrix]
    · have hij : x i + y j ≠ 0 := hxy i j
      have hlj : x l + y j ≠ 0 := hxy l j
      simp only [B, B₁, u, v, hi, if_false, Matrix.of_apply, C, cauchyMatrix]
      field_simp
      ring
  have hBW : B₁.det = W.det := by
    rw [← Matrix.det_transpose B₁, ← Matrix.det_transpose W]
    let c : Fin (n + 1) → K := fun i => if i = l then 0 else 1
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const c l (by simp [c])
    intro i j
    by_cases hi : i = l <;> by_cases hj : j = l
    · subst i; subst j
      simp [B₁, W, c, l, Matrix.transpose]
    · subst i
      simp [W, B₁, c, hj, Matrix.transpose]
    · subst j
      simp [W, B₁, c, hi, Matrix.transpose]
    · simp [W, B₁, c, hi, hj, Matrix.transpose]
  have hW : W = Matrix.of (fun i j => r i * (s j * U i j)) := by
    ext i j
    by_cases hi : i = l <;> by_cases hj : j = l
    · subst i; subst j; simp [W, U, r, s]
    · subst i
      simp [W, U, r, s, hj]
    · subst j
      have hil : x i + y l ≠ 0 := hxy i l
      simp [W, U, B₁, C, cauchyMatrix, r, s, hi]
    · have hij : x i + y j ≠ 0 := hxy i j
      have hil : x i + y l ≠ 0 := hxy i l
      simp only [W, U, B₁, r, s, hi, hj, if_false, Matrix.of_apply, C, cauchyMatrix]
      field_simp
      ring
  have hU : U.det = (cauchyMatrix (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)).det := by
    rw [Matrix.det_succ_row U l, Finset.sum_eq_single l]
    · have hsign : ((-1 : K) ^ ((l : ℕ) + (l : ℕ))) = 1 := by
        simp only [l, Fin.val_last]
        rw [pow_add, ← mul_pow]
        simp
      simp only [U, if_pos rfl, one_mul, hsign]
      have hsub : U.submatrix l.succAbove l.succAbove =
          cauchyMatrix (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) := by
        ext i j
        simp [U, B₁, C, cauchyMatrix, l, Fin.castSucc_ne_last, Matrix.submatrix]
      rw [hsub]
      simp
    · intro j hj hjl
      simp [U, hjl]
    · intro hl
      exact (hl (Finset.mem_univ l)).elim
  calc
    (cauchyMatrix x y).det = C.det := rfl
    _ = B.det := hCB
    _ = (∏ i, u i) * (∏ j, v j) * B₁.det := by
      rw [hB]
      change (Matrix.of fun i j => u i *
        (Matrix.of (fun i j => v j * B₁ i j) i j)).det = _
      rw [Matrix.det_mul_column, Matrix.det_mul_row]
      ring
    _ = (∏ i, u i) * (∏ j, v j) * W.det := by rw [hBW]
    _ = (∏ i, u i) * (∏ j, v j) * ((∏ i, r i) * (∏ j, s j) * U.det) := by
      rw [hW]
      congr 1
      change (Matrix.of fun i j => r i *
        (Matrix.of (fun i j => s j * U i j) i j)).det = _
      rw [Matrix.det_mul_column, Matrix.det_mul_row]
      ring
    _ = (∏ i : Fin n, (x (Fin.last n) - x i.castSucc)) *
        (∏ j : Fin n, 1 / (x (Fin.last n) + y j.castSucc)) *
        (1 / (x (Fin.last n) + y (Fin.last n))) *
        (∏ i : Fin n, 1 / (x i.castSucc + y (Fin.last n))) *
        (∏ j : Fin n, (y (Fin.last n) - y j.castSucc)) *
        (cauchyMatrix (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)).det := by
      rw [hU]
      simp only [u, v, r, s, Fin.prod_univ_castSucc, if_pos, Fin.castSucc_ne_last,
        if_false, mul_one, l]
      ring

/-- **Cauchy determinant.** -/
theorem det_cauchyMatrix : ∀ {n : ℕ} (x y : Fin n → K),
    (∀ i j, x i + y j ≠ 0) →
    (cauchyMatrix x y).det = pairProduct x * pairProduct y / cauchyDenominator x y := by
  intro n
  induction n with
  | zero =>
      intro x y hxy
      simp [cauchyMatrix, cauchyDenominator, pairProduct, pairRow]
  | succ n ih =>
      intro x y hxy
      have hxys : ∀ i j, (x ∘ Fin.castSucc) i + (y ∘ Fin.castSucc) j ≠ 0 := by
        intro i j
        exact hxy i.castSucc j.castSucc
      have hrec := det_cauchyMatrix_castSucc x y hxy
      have ih' := ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) hxys
      have hD : cauchyDenominator (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) ≠ 0 := by
        unfold cauchyDenominator
        apply Finset.prod_ne_zero_iff.mpr
        intro i hi
        apply Finset.prod_ne_zero_iff.mpr
        intro j hj
        exact hxys i j
      have hV : (∏ j : Fin n, (x (Fin.last n) + y j.castSucc)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro j hj
        exact hxy (Fin.last n) j.castSucc
      have hR : (∏ i : Fin n, (x i.castSucc + y (Fin.last n))) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro i hi
        exact hxy i.castSucc (Fin.last n)
      have hdiag : x (Fin.last n) + y (Fin.last n) ≠ 0 := hxy _ _
      have hX : (∏ i : Fin n, (x (Fin.last n) - x i.castSucc)) =
          (-1 : K) ^ n * ∏ i : Fin n, (x i.castSucc - x (Fin.last n)) := by
        calc
          (∏ i : Fin n, (x (Fin.last n) - x i.castSucc)) =
              ∏ i : Fin n, -(x i.castSucc - x (Fin.last n)) := by
            apply Finset.prod_congr rfl
            intro i hi
            ring
          _ = (-1 : K) ^ n * ∏ i : Fin n, (x i.castSucc - x (Fin.last n)) := by
            rw [Finset.prod_neg]
            simp
      have hY : (∏ j : Fin n, (y (Fin.last n) - y j.castSucc)) =
          (-1 : K) ^ n * ∏ j : Fin n, (y j.castSucc - y (Fin.last n)) := by
        calc
          (∏ j : Fin n, (y (Fin.last n) - y j.castSucc)) =
              ∏ j : Fin n, -(y j.castSucc - y (Fin.last n)) := by
            apply Finset.prod_congr rfl
            intro j hj
            ring
          _ = (-1 : K) ^ n * ∏ j : Fin n, (y j.castSucc - y (Fin.last n)) := by
            rw [Finset.prod_neg]
            simp
      have hOne : ((-1 : K) ^ n) * ((-1 : K) ^ n) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        simp
      have hUS : (∏ i : Fin n, (x (Fin.last n) - x i.castSucc)) *
          (∏ j : Fin n, (y (Fin.last n) - y j.castSucc)) =
          (∏ i : Fin n, (x i.castSucc - x (Fin.last n))) *
          (∏ j : Fin n, (y j.castSucc - y (Fin.last n))) := by
        rw [hX, hY]
        linear_combination
          ((∏ i : Fin n, (x i.castSucc - x (Fin.last n))) *
            (∏ j : Fin n, (y j.castSucc - y (Fin.last n)))) * hOne
      rw [hrec, ih', pairProduct_castSucc, pairProduct_castSucc,
        cauchyDenominator_castSucc]
      simp only [one_div, Finset.prod_inv_distrib]
      field_simp [hD, hV, hR, hdiag]
      linear_combination
        (pairProduct (x ∘ Fin.castSucc) * pairProduct (y ∘ Fin.castSucc)) * hUS

end LargestTypicalDegrees
