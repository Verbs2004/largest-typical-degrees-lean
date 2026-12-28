import BesselFinitePerturbation

open scoped BigOperators Matrix ENNReal Topology Nat NNReal Classical
open Finset MeasureTheory Filter Set
namespace LargestTypicalDegrees.Concentration

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- A two-element subtype indexed by `Fin 2`. -/
def pairEquiv {i j : ι} (hij : i ≠ j) : Fin 2 ≃ ({i, j} : Finset ι) where
  toFun k := ⟨![i, j] k, by
    fin_cases k
    · exact Finset.mem_insert_self i {j}
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
  invFun x := if x.1 = i then 0 else 1
  left_inv k := by
    fin_cases k <;> simp [hij, hij.symm]
  right_inv x := by
    apply Subtype.ext
    by_cases hi : x.1 = i
    · simp [hi]
    · have hj : x.1 = j := by
        have hx := x.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        exact hx.resolve_left hi
      simp [hi, hj, hij, hij.symm]

lemma principalMinor_pair (K : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    principalMinor K {i, j} = K i i * K j j - K i j * K j i := by
  let e := (pairEquiv hij).symm
  have hdet := Matrix.det_reindex_self e
    (K.submatrix ((↑) : ({i, j} : Finset ι) → ι) ((↑) : ({i, j} : Finset ι) → ι))
  rw [principalMinor]
  rw [← hdet]
  rw [Matrix.det_fin_two]
  simp [Matrix.reindex, e, pairEquiv, Matrix.submatrix_apply]

end
end LargestTypicalDegrees.Concentration
