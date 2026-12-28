import Mathlib

/-!
# The center of a finite group algebra

A central element of `ℂ[G]` is the same as a complex class function.  This is
proved directly by commutation with the group basis elements.
-/

noncomputable section

open scoped BigOperators Classical

namespace LargestTypicalDegrees

/-- Complex class functions on a group. -/
def complexClassFunctions (G : Type*) [Group G] : Submodule ℂ (G → ℂ) where
  carrier := {f | ∀ {x y : G}, IsConj x y → f x = f y}
  zero_mem' := by
    change ∀ {x y : G}, IsConj x y → (0 : G → ℂ) x = (0 : G → ℂ) y
    intros
    rfl
  add_mem' := by
    intro f g hf hg x y hxy
    dsimp
    rw [hf hxy, hg hxy]
  smul_mem' := by
    intro c f hf x y hxy
    dsimp
    rw [hf hxy]

/-- Complex class functions are functions on conjugacy classes. -/
noncomputable def complexClassFunctionsEquiv (G : Type*) [Group G] :
    complexClassFunctions G ≃ₗ[ℂ] (ConjClasses G → ℂ) where
  toFun f := Quotient.lift (fun x : G => f.1 x) (fun _ _ h => f.2 h)
  invFun q := ⟨fun x => q (ConjClasses.mk x), by
    intro x y hxy
    exact congrArg q (ConjClasses.mk_eq_mk_iff_isConj.mpr hxy)⟩
  map_add' f g := by
    funext C
    refine Quotient.inductionOn C ?_
    intro x
    rfl
  map_smul' c f := by
    funext C
    refine Quotient.inductionOn C ?_
    intro x
    rfl
  left_inv f := by
    apply Subtype.ext
    funext x
    rfl
  right_inv q := by
    funext C
    refine Quotient.inductionOn C ?_
    intro x
    rfl

@[simp] theorem complexClassFunctionsEquiv_mk {G : Type*} [Group G]
    (f : complexClassFunctions G) (x : G) :
    (complexClassFunctionsEquiv G) f (ConjClasses.mk x) = f.1 x := rfl

/-- The dimension of complex class functions is the number of classes. -/
theorem finrank_complexClassFunctions (G : Type*) [Group G]
    [Fintype (ConjClasses G)] :
    Module.finrank ℂ (complexClassFunctions G) = Fintype.card (ConjClasses G) := by
  rw [(complexClassFunctionsEquiv G).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- Group-algebra element attached to a function on conjugacy classes. -/
noncomputable def groupAlgebraOfClass {G : Type*} [Group G] [Fintype G]
    (q : ConjClasses G → ℂ) : MonoidAlgebra ℂ G :=
  ∑ x : G, q (ConjClasses.mk x) • MonoidAlgebra.single x 1

@[simp] theorem coeff_groupAlgebraOfClass {G : Type*} [Group G] [Fintype G]
    (q : ConjClasses G → ℂ) (x : G) :
    (groupAlgebraOfClass q).coeff x = q (ConjClasses.mk x) := by
  simp [groupAlgebraOfClass, Finsupp.single_apply]

/-- A class function is central in the group algebra. -/
theorem groupAlgebraOfClass_central {G : Type*} [Group G] [Fintype G]
    (q : ConjClasses G → ℂ) :
    groupAlgebraOfClass q ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) := by
  rw [Subalgebra.mem_center_iff]
  intro a
  induction a using MonoidAlgebra.induction_on with
  | of g =>
      change MonoidAlgebra.single g 1 * groupAlgebraOfClass q =
        groupAlgebraOfClass q * MonoidAlgebra.single g 1
      ext x
      simp only [MonoidAlgebra.single_mul_apply, MonoidAlgebra.mul_single_apply,
        one_mul, mul_one, coeff_groupAlgebraOfClass]
      congr 1
      apply ConjClasses.mk_eq_mk_iff_isConj.mpr
      refine isConj_iff.mpr ⟨g, ?_⟩
      simp
  | add a b ha hb => simp only [add_mul, mul_add, ha, hb]
  | smul r a ha => simp only [smul_mul_assoc, mul_smul_comm, ha]

/-- Coefficients of a central group-algebra element are class functions. -/
theorem isConj_coeff_of_central {G : Type*} [Group G] [Fintype G]
    (z : MonoidAlgebra ℂ G) (hz : z ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G))
    {x y : G} (hxy : IsConj x y) : z.coeff x = z.coeff y := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hxy
  have h := Subalgebra.mem_center_iff.mp hz (MonoidAlgebra.single g 1)
  have hc := congrArg (fun a : MonoidAlgebra ℂ G => a.coeff (g * x)) h
  simp only [MonoidAlgebra.single_mul_apply, MonoidAlgebra.mul_single_apply,
    one_mul, mul_one] at hc
  rw [hg] at hc
  simpa using hc

/-- The center of a finite complex group algebra is linearly equivalent to the
space of complex class functions. -/
noncomputable def groupAlgebraCenterEquiv (G : Type*) [Group G] [Fintype G] :
    Subalgebra.center ℂ (MonoidAlgebra ℂ G) ≃ₗ[ℂ] complexClassFunctions G where
  toFun z := ⟨fun x => z.1.coeff x, fun hxy => isConj_coeff_of_central z.1 z.2 hxy⟩
  invFun f := ⟨groupAlgebraOfClass
      ((complexClassFunctionsEquiv G) f), groupAlgebraOfClass_central _⟩
  map_add' z w := by
    apply Subtype.ext
    funext x
    rfl
  map_smul' c z := by
    apply Subtype.ext
    funext x
    rfl
  left_inv z := by
    apply Subtype.ext
    ext x
    rw [coeff_groupAlgebraOfClass]
    exact complexClassFunctionsEquiv_mk _ x
  right_inv f := by
    apply Subtype.ext
    funext x
    change (groupAlgebraOfClass ((complexClassFunctionsEquiv G) f)).coeff x = f.1 x
    rw [coeff_groupAlgebraOfClass, complexClassFunctionsEquiv_mk]

/-- The complex dimension of the group-algebra center is the class number. -/
theorem finrank_groupAlgebraCenter (G : Type*) [Group G] [Fintype G]
    [Fintype (ConjClasses G)] :
    Module.finrank ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ G)) =
      Fintype.card (ConjClasses G) := by
  rw [(groupAlgebraCenterEquiv G).finrank_eq, finrank_complexClassFunctions]

end LargestTypicalDegrees
