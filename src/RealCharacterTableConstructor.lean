import Kronecker

/-!
# Constructing real character tables from an orthonormal class basis

This module reduces the character-table interface used by the Kronecker
development to the standard first orthogonality relation, completeness on
class functions, and integrality of the triple character averages. Product
expansion, column orthogonality, and the regular-character identity are proved
rather than assumed.
-/

namespace LargestTypicalDegrees

open scoped BigOperators Classical
open Finset

/-- Real-valued class functions, as a submodule of all functions on `G`. -/
def realClassFunctions (G : Type*) [Group G] : Submodule ℝ (G → ℝ) where
  carrier := {f | ∀ {x y : G}, IsConj x y → f x = f y}
  zero_mem' := by
    change ∀ {x y : G}, IsConj x y → (0 : G → ℝ) x = (0 : G → ℝ) y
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

/-- A real class function is exactly a function on conjugacy classes. -/
noncomputable def realClassFunctionsEquiv (G : Type*) [Group G] :
    realClassFunctions G ≃ₗ[ℝ] (ConjClasses G → ℝ) where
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

/-- Input for a real character table: an orthonormal family of real class
functions, indexed by as many elements as there are conjugacy classes, with
natural-valued triple averages. -/
structure RealCharacterTableInput (G : Type*) [Group G] [Fintype G] where
  Index : Type*
  [fintypeIndex : Fintype Index]
  degree : Index → ℕ
  char : Index → G → ℝ
  coeff : Index → Index → Index → ℕ
  degree_pos : ∀ a, 0 < degree a
  char_one : ∀ a, char a 1 = (degree a : ℝ)
  char_isConj : ∀ a {x y : G}, IsConj x y → char a x = char a y
  row : ∀ a b, (Nat.card G : ℝ)⁻¹ * ∑ x : G, char a x * char b x =
    if a = b then 1 else 0
  card_eq : Nat.card Index = Nat.card (ConjClasses G)
  coeff_eq : ∀ a b c, (coeff a b c : ℝ) =
    (Nat.card G : ℝ)⁻¹ * ∑ x : G, char a x * char b x * char c x

namespace RealCharacterTableInput

variable {G : Type*} [Group G] [Fintype G]
variable (D : RealCharacterTableInput G)

local instance : Fintype D.Index := D.fintypeIndex

/-- Orthonormality recovers every coefficient of an expansion in the given
family. No appeal to a second orthogonality relation is needed. -/
theorem expansion_coeff {f : G → ℝ} {w : D.Index → ℝ}
    (hw : ∀ x, f x = ∑ a, w a * D.char a x) (b : D.Index) :
    (Nat.card G : ℝ)⁻¹ * ∑ x : G, f x * D.char b x = w b := by
  calc
    _ = ∑ a, w a * ((Nat.card G : ℝ)⁻¹ *
        ∑ x : G, D.char a x * D.char b x) := by
      simp_rw [hw, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = w b := by
      have hr (a : D.Index) :
          (Nat.card G : ℝ)⁻¹ * ∑ x : G, D.char a x * D.char b x =
            if a = b then 1 else 0 := D.row a b
      simp_rw [hr]
      simp

/-- The given characters, viewed in the submodule of real class functions. -/
def charClass (a : D.Index) : realClassFunctions G :=
  ⟨D.char a, fun h => D.char_isConj a h⟩

/-- The dimension of the space of real class functions is the number of
conjugacy classes. -/
theorem finrank_realClassFunctions :
    Module.finrank ℝ (realClassFunctions G) = Fintype.card (ConjClasses G) := by
  rw [(realClassFunctionsEquiv G).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- First orthogonality makes the given class functions linearly independent. -/
theorem linearIndependent_charClass : LinearIndependent ℝ D.charClass := by
  rw [Fintype.linearIndependent_iff]
  intro w hw b
  have hwf : ∀ x, (fun _ : G => (0 : ℝ)) x = ∑ a, w a * D.char a x := by
    intro x
    have hx := congrArg (fun z : realClassFunctions G => z.1 x) hw
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero,
      Finset.sum_apply, Pi.smul_apply] at hx
    change (∑ a, w a • D.char a x) = 0 at hx
    simpa [smul_eq_mul] using hx.symm
  have hz := D.expansion_coeff hwf b
  simp only [zero_mul, Finset.sum_const_zero, mul_zero] at hz
  exact hz.symm

/-- The conjugacy-class count upgrades an orthonormal family to a basis of the
class functions. -/
theorem complete : ∀ f : G → ℝ,
    (∀ {x y : G}, IsConj x y → f x = f y) →
    ∃ w : D.Index → ℝ, ∀ x, f x = ∑ a, w a * D.char a x := by
  have hc : Fintype.card D.Index = Fintype.card (ConjClasses G) := by
    simpa only [Nat.card_eq_fintype_card] using D.card_eq
  have hcard : Fintype.card D.Index = Module.finrank ℝ (realClassFunctions G) := by
    rw [hc, finrank_realClassFunctions (G := G)]
  let B := basisOfLinearIndependentOfCardEqFinrank' (K := ℝ)
    D.charClass D.linearIndependent_charClass hcard
  have hBc (a : D.Index) : B a = D.charClass a := by
    change basisOfLinearIndependentOfCardEqFinrank' (K := ℝ)
      D.charClass D.linearIndependent_charClass hcard a = D.charClass a
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  intro f hf
  let v : realClassFunctions G := ⟨f, hf⟩
  refine ⟨fun a => B.repr v a, ?_⟩
  intro x
  have hB := B.sum_repr v
  have hx := congrArg (fun z : realClassFunctions G => z.1 x) hB
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, hBc] at hx
  change (∑ a, B.repr v a • D.char a x) = f x at hx
  simpa [smul_eq_mul] using hx.symm

/-- The pointwise product of two class functions is a class function. -/
theorem isConj_mul {a b : D.Index} {x y : G} (h : IsConj x y) :
    D.char a x * D.char b x = D.char a y * D.char b y := by
  rw [D.char_isConj a h, D.char_isConj b h]

/-- Product expansion follows from completeness and first orthogonality. -/
theorem product_expansion (a b : D.Index) (x : G) :
    D.char a x * D.char b x =
      ∑ c, (D.coeff a b c : ℝ) * D.char c x := by
  obtain ⟨w, hw⟩ := D.complete (fun x => D.char a x * D.char b x)
    (fun h => D.isConj_mul h)
  have hwc (c : D.Index) : w c = (D.coeff a b c : ℝ) := by
    rw [← D.expansion_coeff hw c, D.coeff_eq]
  rw [hw x]
  apply Finset.sum_congr rfl
  intro c _
  rw [hwc c]

end RealCharacterTableInput

end LargestTypicalDegrees

namespace LargestTypicalDegrees.RealCharacterTableInput

open scoped BigOperators Classical
open Finset

variable {G : Type*} [Group G] [Fintype G]
variable (D : RealCharacterTableInput G)

local instance : Fintype D.Index := D.fintypeIndex

/-- Summing a class function over one conjugacy class. -/
theorem sum_ite_isConj_char (a : D.Index) (y : G) :
    (∑ x : G, if IsConj x y then D.char a x else 0) =
      (Nat.card {x : G // IsConj x y} : ℝ) * D.char a y := by
  rw [← Finset.sum_filter]
  have h := Finset.sum_congr (s₁ := Finset.univ.filter fun x : G => IsConj x y)
    (s₂ := Finset.univ.filter fun x : G => IsConj x y) rfl
    (fun x hx => D.char_isConj a (Finset.mem_filter.mp hx).2)
  rw [h]
  simp only [Finset.sum_const, nsmul_eq_mul]
  congr 1
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Orbit--stabilizer in the real form used for column orthogonality. -/
theorem conjugacyCard_mul_centralizer (y : G) :
    (Nat.card {x : G // IsConj x y} : ℝ) *
        (Nat.card (MulAction.stabilizer (ConjAct G) y) : ℝ) =
      (Nat.card G : ℝ) := by
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) y
  have he : MulAction.orbit (ConjAct G) y ≃ {x : G // IsConj x y} :=
    Equiv.subtypeEquivRight (fun x => ConjAct.mem_orbit_conjAct)
  have hc : Nat.card (MulAction.orbit (ConjAct G) y) =
      Nat.card {x : G // IsConj x y} := Nat.card_congr he
  have hc' : Fintype.card (MulAction.orbit (ConjAct G) y) =
      Fintype.card {x : G // IsConj x y} := by
    simpa only [Nat.card_eq_fintype_card] using hc
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ← hc']
  exact_mod_cast h

end LargestTypicalDegrees.RealCharacterTableInput

namespace LargestTypicalDegrees.RealCharacterTableInput

open scoped BigOperators Classical
open Finset

variable {G : Type*} [Group G] [Fintype G]
variable (D : RealCharacterTableInput G)

local instance : Fintype D.Index := D.fintypeIndex

/-- Expansion of the indicator of a conjugacy class. Its coefficients are the
values at the class divided by the centralizer size. -/
theorem classIndicator_expansion (x y : G) :
    (if IsConj y x then (1 : ℝ) else 0) =
      ∑ a, ((Nat.card (MulAction.stabilizer (ConjAct G) x) : ℝ)⁻¹ *
        D.char a x) * D.char a y := by
  obtain ⟨w, hw⟩ := D.complete (fun z : G => if IsConj z x then (1 : ℝ) else 0) (by
    intro u v huv
    by_cases hu : IsConj u x
    · have hv : IsConj v x := huv.symm.trans hu
      rw [if_pos hu, if_pos hv]
    · have hv : ¬ IsConj v x := fun hv => hu (huv.trans hv)
      rw [if_neg hu, if_neg hv])
  have hwc (a : D.Index) : w a =
      (Nat.card (MulAction.stabilizer (ConjAct G) x) : ℝ)⁻¹ * D.char a x := by
    rw [← D.expansion_coeff hw a]
    simp only [ite_mul, one_mul, zero_mul]
    rw [D.sum_ite_isConj_char]
    have hcard := conjugacyCard_mul_centralizer (G := G) x
    have hN : (0 : ℝ) < Nat.card G := by exact_mod_cast Nat.card_pos
    have hC : (0 : ℝ) < Nat.card (MulAction.stabilizer (ConjAct G) x) := by
      exact_mod_cast Nat.card_pos
    have heq : (Nat.card G : ℝ)⁻¹ * (Nat.card {z : G // IsConj z x} : ℝ) =
        (Nat.card (MulAction.stabilizer (ConjAct G) x) : ℝ)⁻¹ := by
      field_simp [ne_of_gt hN, ne_of_gt hC]
      nlinarith
    rw [← mul_assoc, heq]
  rw [hw y]
  apply Finset.sum_congr rfl
  intro a _
  rw [hwc a]

/-- Column orthogonality, with the arguments oriented for direct expansion of
the conjugacy-class indicator of `x`. -/
theorem column_aux (x y : G) :
    (∑ a, D.char a y * D.char a x) =
      if IsConj y x then
        (Nat.card (MulAction.stabilizer (ConjAct G) x) : ℝ) else 0 := by
  have h := D.classIndicator_expansion x y
  have hC : (Nat.card (MulAction.stabilizer (ConjAct G) x) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos : 0 < Nat.card (MulAction.stabilizer (ConjAct G) x)).ne'
  have hscale :
      (∑ a, D.char a y * D.char a x) =
        (Nat.card (MulAction.stabilizer (ConjAct G) x) : ℝ) *
          ∑ a, ((Nat.card (MulAction.stabilizer (ConjAct G) x) : ℝ)⁻¹ *
            D.char a x) * D.char a y := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    field_simp
  rw [hscale, ← h]
  by_cases hyx : IsConj y x
  · rw [if_pos hyx, if_pos hyx, mul_one]
  · rw [if_neg hyx, if_neg hyx, mul_zero]

/-- The conjugation centralizer of the identity is the whole group. -/
theorem centralizer_one :
    (Nat.card (MulAction.stabilizer (ConjAct G) (1 : G)) : ℝ) =
      (Nat.card G : ℝ) := by
  have hstab : MulAction.stabilizer (ConjAct G) (1 : G) = ⊤ := by
    ext z
    simp [MulAction.mem_stabilizer_iff]
  rw [hstab]
  simp [Nat.card_eq_fintype_card]

/-- The regular-character identity is column orthogonality at the identity. -/
theorem regular (x : G) :
    (∑ a, (D.degree a : ℝ) * D.char a x) =
      if x = 1 then (Nat.card G : ℝ) else 0 := by
  have h := D.column_aux 1 x
  rw [centralizer_one (G := G)] at h
  simp only [D.char_one, isConj_one_left] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The constructor reduces the original `RealCharacterTable` interface to
orthogonality, completeness, and the natural triple averages. -/
def toRealCharacterTable (D : RealCharacterTableInput G) : RealCharacterTable G where
  Index := D.Index
  fintypeIndex := D.fintypeIndex
  degree := D.degree
  char := D.char
  coeff := D.coeff
  degree_pos := D.degree_pos
  char_one := D.char_one
  coeff_eq := D.coeff_eq
  product_expansion := D.product_expansion
  regular := D.regular
  column := by
    intro x y
    have hsum : (∑ a, D.char a x * D.char a y) =
        ∑ a, D.char a y * D.char a x := by
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [hsum, D.column_aux]
    by_cases hxy : IsConj x y
    · have hyx : IsConj y x := hxy.symm
      rw [if_pos hxy, if_pos hyx]
    · have hyx : ¬ IsConj y x := fun hyx => hxy hyx.symm
      rw [if_neg hxy, if_neg hyx]

end LargestTypicalDegrees.RealCharacterTableInput
