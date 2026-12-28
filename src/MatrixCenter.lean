import GroupAlgebraCenter

/-!
# Centers of products of matrix algebras

The center of `Π i, Matrix (Fin (d i)) ... ℂ` is one scalar per block.
Together with the group-algebra center calculation, this identifies the number
of Wedderburn blocks with the number of conjugacy classes.
-/

noncomputable section

open scoped BigOperators Classical

namespace LargestTypicalDegrees

/-- Central elements in a product of nontrivial complex matrix algebras are
precisely scalar matrices in each block. -/
noncomputable def centerPiMatrixEquiv {n : ℕ} (d : Fin n → ℕ)
    [∀ i, NeZero (d i)] :
    Subalgebra.center ℂ (Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) ≃ₗ[ℂ]
      (Fin n → ℂ) where
  toFun z i := z.1 i default default
  invFun q := ⟨fun i => Matrix.scalar _ (q i), by
    rw [Subalgebra.mem_center_iff]
    intro b
    funext i
    exact (Matrix.scalar_commute (q i) (fun _ => Commute.all _ _) (b i)).symm⟩
  map_add' z w := by
    funext i
    rfl
  map_smul' c z := by
    funext i
    rfl
  left_inv z := by
    apply Subtype.ext
    funext i
    have hzi : z.1 i ∈ Subalgebra.center ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
      rw [Subalgebra.mem_center_iff]
      intro b
      have h := Subalgebra.mem_center_iff.mp z.2 (Pi.single i b)
      simpa using congrFun h i
    rw [Algebra.IsCentral.center_eq_bot ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ)] at hzi
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hzi
    change Matrix.scalar _ (z.1 i default default) = z.1 i
    have hcc := congrArg (fun m : Matrix (Fin (d i)) (Fin (d i)) ℂ =>
      m default default) hc
    simp [Matrix.algebraMap_matrix_apply] at hcc
    calc
      Matrix.scalar (Fin (d i)) (z.1 i default default) =
          Matrix.scalar (Fin (d i)) c := congrArg (Matrix.scalar (Fin (d i))) hcc.symm
      _ = (algebraMap ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ)) c := rfl
      _ = z.1 i := hc
  right_inv q := by
    funext i
    change (Matrix.scalar (Fin (d i)) (q i)) default default = q i
    simp [Matrix.scalar_apply]

/-- The center of a product of matrix algebras has one dimension per block. -/
theorem finrank_centerPiMatrix {n : ℕ} (d : Fin n → ℕ) [∀ i, NeZero (d i)] :
    Module.finrank ℂ
      (Subalgebra.center ℂ (Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) = n := by
  rw [(centerPiMatrixEquiv d).finrank_eq, Module.finrank_fin_fun]

/-- Transport the center across an algebra equivalence. -/
noncomputable def centerAlgEquiv {A B : Type*} [Semiring A] [Semiring B]
    [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) :
    Subalgebra.center ℂ A ≃ₗ[ℂ] Subalgebra.center ℂ B where
  toFun z := ⟨e z.1, by
    rw [Subalgebra.mem_center_iff]
    intro b
    apply e.symm.injective
    simpa only [map_mul, AlgEquiv.symm_apply_apply] using
      Subalgebra.mem_center_iff.mp z.2 (e.symm b)⟩
  invFun z := ⟨e.symm z.1, by
    rw [Subalgebra.mem_center_iff]
    intro a
    apply e.injective
    simpa only [map_mul, AlgEquiv.apply_symm_apply] using
      Subalgebra.mem_center_iff.mp z.2 (e a)⟩
  map_add' z w := by
    apply Subtype.ext
    simp
  map_smul' c z := by
    apply Subtype.ext
    simp
  left_inv z := by
    apply Subtype.ext
    exact e.symm_apply_apply z.1
  right_inv z := by
    apply Subtype.ext
    exact e.apply_symm_apply z.1

/-- The number of Wedderburn blocks of a finite complex group algebra is its
number of conjugacy classes. -/
theorem exists_wedderburn_card_eq_class (G : Type*) [Group G] [Fintype G]
    [Fintype (ConjClasses G)] :
    ∃ (n : ℕ) (d : Fin n → ℕ) (_ : ∀ i, NeZero (d i))
      (e : MonoidAlgebra ℂ G ≃ₐ[ℂ]
        Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ),
      n = Fintype.card (ConjClasses G) := by
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  letI (i : Fin n) : NeZero (d i) := hd i
  refine ⟨n, d, hd, e, ?_⟩
  calc
    n = Module.finrank ℂ
        (Subalgebra.center ℂ (Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ)) :=
      (finrank_centerPiMatrix d).symm
    _ = Module.finrank ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :=
      (centerAlgEquiv e).finrank_eq.symm
    _ = Fintype.card (ConjClasses G) := finrank_groupAlgebraCenter G

end LargestTypicalDegrees
