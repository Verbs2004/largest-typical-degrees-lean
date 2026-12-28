import TrivialCharacterTable

/-!
# The real character table of `Sym 2`

The two irreducible real characters are the trivial character and the sign.
Sign gives a multiplicative equivalence with `ℤˣ`, which supplies enumeration,
commutativity, and the two conjugacy classes without unfolding permutations.
-/

namespace LargestTypicalDegrees

open scoped BigOperators Classical
open Finset

/-- Sign identifies the symmetric group on two letters with the two-element
group of integer units. -/
noncomputable def signMulEquivSym2 : Sym 2 ≃* ℤˣ :=
  MulEquiv.ofBijective Equiv.Perm.sign <|
    (Fintype.bijective_iff_surjective_and_card _).2 ⟨
      Equiv.Perm.sign_surjective (Fin 2), by
        norm_num [Fintype.card_perm, Fintype.card_units_int]⟩

/-- The underlying equivalence of types. -/
noncomputable def signEquivSym2 : Sym 2 ≃ ℤˣ := signMulEquivSym2.toEquiv

/-- The nonidentity element, viewed as the sign-bearing permutation. -/
noncomputable def oddPerm : Sym 2 := signEquivSym2.symm (-1)

@[simp] theorem signMulEquivSym2_apply (x : Sym 2) :
    signMulEquivSym2 x = Equiv.Perm.sign x := rfl

@[simp] theorem signEquivSym2_apply (x : Sym 2) :
    signEquivSym2 x = Equiv.Perm.sign x := rfl

@[simp] theorem signEquivSym2_one : signEquivSym2 1 = 1 := by
  exact map_one signMulEquivSym2

@[simp] theorem signEquivSym2_odd : signEquivSym2 oddPerm = -1 := by
  exact signEquivSym2.apply_symm_apply _

@[simp] theorem signEquivSym2_symm_one : signEquivSym2.symm 1 = 1 := by
  rw [signEquivSym2.symm_apply_eq, signEquivSym2_one]

theorem natCard_sym2 : Nat.card (Sym 2) = 2 := by
  rw [Nat.card_congr signEquivSym2, Nat.card_eq_fintype_card, Fintype.card_units_int]

theorem fintypeCard_sym2 : Fintype.card (Sym 2) = 2 := by
  rw [← Nat.card_eq_fintype_card, natCard_sym2]

/-- Sums over the two integer units. -/
theorem sum_units_int (F : ℤˣ → ℝ) : ∑ u, F u = F 1 + F (-1) := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Int.units_eq_one_or u
  rw [huniv]
  simp

/-- Every real-valued sum over `Sym 2` has two explicit summands. -/
theorem sum_sym2 (F : Sym 2 → ℝ) : ∑ x, F x = F 1 + F oddPerm := by
  calc
    _ = ∑ u : ℤˣ, F (signEquivSym2.symm u) :=
      Fintype.sum_equiv signEquivSym2 F (fun u => F (signEquivSym2.symm u)) (by
        intro x
        rw [signEquivSym2.symm_apply_apply])
    _ = F (signEquivSym2.symm 1) + F (signEquivSym2.symm (-1)) := sum_units_int _
    _ = F 1 + F oddPerm := by
      rw [signEquivSym2_symm_one]
      rfl

/-- The sign character coerced to the reals. -/
def permSignReal (x : Sym 2) : ℝ := ((Equiv.Perm.sign x : ℤ) : ℝ)

@[simp] theorem permSignReal_one : permSignReal 1 = 1 := by
  norm_num [permSignReal]

@[simp] theorem permSignReal_odd : permSignReal oddPerm = -1 := by
  have h : Equiv.Perm.sign oddPerm = -1 := signEquivSym2_odd
  rw [permSignReal, h]
  norm_num

@[simp] theorem permSignReal_mul (x y : Sym 2) :
    permSignReal (x * y) = permSignReal x * permSignReal y := by
  simp [permSignReal, Equiv.Perm.sign_mul]

/-- The two-element group is commutative, as transported by sign. -/
theorem mul_comm_sym2 (x y : Sym 2) : x * y = y * x := by
  apply signMulEquivSym2.injective
  simp only [map_mul]
  exact mul_comm _ _

/-- Conjugacy in `Sym 2` is equality. -/
theorem isConj_iff_eq_sym2 {x y : Sym 2} : IsConj x y ↔ x = y := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := isConj_iff.mp h
    calc
      x = x * z * z⁻¹ := by simp
      _ = z * x * z⁻¹ := by rw [mul_comm_sym2 x z]
      _ = y := hz
  · rintro rfl
    exact IsConj.refl x

/-- The quotient map to conjugacy classes is bijective in rank two. -/
noncomputable def conjClassesEquivSym2 : Sym 2 ≃ ConjClasses (Sym 2) :=
  Equiv.ofBijective ConjClasses.mk ⟨
    fun _ _ h => isConj_iff_eq_sym2.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h),
    ConjClasses.mk_surjective⟩

theorem natCard_conjClasses_sym2 : Nat.card (ConjClasses (Sym 2)) = 2 :=
  (Nat.card_congr conjClassesEquivSym2).symm.trans natCard_sym2

theorem fintypeCard_conjClasses_sym2 : Fintype.card (ConjClasses (Sym 2)) = 2 := by
  rw [← Nat.card_eq_fintype_card, natCard_conjClasses_sym2]

/-- The trivial character (`false`) and sign character (`true`). -/
def sym2Char (a : Bool) (x : Sym 2) : ℝ :=
  if a then permSignReal x else 1

/-- Kronecker coefficients of two order-two characters, indexed by xor. -/
def sym2Coeff (a b c : Bool) : ℕ :=
  if c = Bool.xor a b then 1 else 0

/-- The complete orthonormal-class input for `Sym 2`. -/
noncomputable def symmetricGroupInput2 : RealCharacterTableInput (Sym 2) where
  Index := Bool
  degree := fun _ => 1
  char := sym2Char
  coeff := sym2Coeff
  degree_pos := by intros; norm_num
  char_one := by intro a; cases a <;> simp [sym2Char]
  char_isConj := by
    intro a x y hxy
    have h : x = y := isConj_iff_eq_sym2.mp hxy
    rw [h]
  row := by
    intro a b
    cases a <;> cases b <;>
      norm_num [sym2Char, sum_sym2, fintypeCard_sym2]
  card_eq := by
    simp [fintypeCard_conjClasses_sym2]
  coeff_eq := by
    intro a b c
    cases a <;> cases b <;> cases c <;>
      norm_num [sym2Coeff, sym2Char, sum_sym2, fintypeCard_sym2]

/-- The actual real character table of `Sym 2`, with product expansion,
regular-character identity, and column orthogonality proved by the general
constructor. -/
noncomputable def symmetricGroupTable2 : RealCharacterTable (Sym 2) :=
  symmetricGroupInput2.toRealCharacterTable

end LargestTypicalDegrees
