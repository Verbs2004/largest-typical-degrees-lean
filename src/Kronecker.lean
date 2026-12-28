import Mathlib

/-!
# Finite Kronecker-coefficient identities

This file isolates the finite character-theoretic calculations used in Section 6
of *The largest and typical degrees of the symmetric group*.  The elementary
bounds do not depend on a particular construction of the irreducible characters.
-/

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset

section MultiplicityBounds

variable {ι : Type*} [Fintype ι]

/-- A one-term bound from the degree expansion of a tensor product. -/
theorem kron_mul_degree_le_left {d : ι → ℕ} {g : ι → ι → ι → ℕ}
    (hexpand : ∀ a b, ∑ c, (g a b c : ℝ) * (d c : ℝ) = (d a : ℝ) * (d b : ℝ))
    (a b c : ι) :
    (g a b c : ℝ) * (d c : ℝ) ≤ (d a : ℝ) * (d b : ℝ) := by
  rw [← hexpand a b]
  exact Finset.single_le_sum
    (fun c _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ c)

/-- The second mixed bound, after interchanging the last two Kronecker indices. -/
theorem kron_mul_degree_le_right {d : ι → ℕ} {g : ι → ι → ι → ℕ}
    (hexpand : ∀ a b, ∑ c, (g a b c : ℝ) * (d c : ℝ) = (d a : ℝ) * (d b : ℝ))
    (hsymm : ∀ a b c, g a b c = g a c b) (a b c : ι) :
    (g a b c : ℝ) * (d b : ℝ) ≤ (d a : ℝ) * (d c : ℝ) := by
  rw [hsymm a b c]
  exact kron_mul_degree_le_left hexpand a c b

/-- Pak--Panova--Yeliussizov's bound `g(λ,μ,ν) ≤ f^λ`.
Only the degree expansion and positivity of the degrees are needed. -/
theorem kron_le_degree_left {d : ι → ℕ} {g : ι → ι → ι → ℕ}
    (hd : ∀ a, 0 < d a)
    (hexpand : ∀ a b, ∑ c, (g a b c : ℝ) * (d c : ℝ) = (d a : ℝ) * (d b : ℝ))
    (hsymm : ∀ a b c, g a b c = g a c b) (a b c : ι) :
    (g a b c : ℝ) ≤ (d a : ℝ) := by
  have h₁ := kron_mul_degree_le_left hexpand a b c
  have h₂ := kron_mul_degree_le_right hexpand hsymm a b c
  have hb : (0 : ℝ) < (d b : ℝ) := by exact_mod_cast hd b
  have hc : (0 : ℝ) < (d c : ℝ) := by exact_mod_cast hd c
  have hmul := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have hsq : (g a b c : ℝ) ^ 2 * ((d b : ℝ) * (d c : ℝ)) ≤
      (d a : ℝ) ^ 2 * ((d b : ℝ) * (d c : ℝ)) := by
    nlinarith
  have hsq' : (g a b c : ℝ) ^ 2 ≤ (d a : ℝ) ^ 2 :=
    le_of_mul_le_mul_right hsq (mul_pos hb hc)
  exact (sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp hsq'

/-- The same maximal bound in each of the three positions. -/
theorem kron_le_degree_min {d : ι → ℕ} {g : ι → ι → ι → ℕ}
    (hd : ∀ a, 0 < d a)
    (hexpand : ∀ a b, ∑ c, (g a b c : ℝ) * (d c : ℝ) = (d a : ℝ) * (d b : ℝ))
    (hsymm₁₂ : ∀ a b c, g a b c = g b a c)
    (hsymm₂₃ : ∀ a b c, g a b c = g a c b) (a b c : ι) :
    (g a b c : ℝ) ≤ min (min (d a : ℝ) (d b : ℝ)) (d c : ℝ) := by
  have ha := kron_le_degree_left hd hexpand hsymm₂₃ a b c
  have hb : (g a b c : ℝ) ≤ (d b : ℝ) := by
    rw [hsymm₁₂ a b c]
    exact kron_le_degree_left hd hexpand hsymm₂₃ b a c
  have hc : (g a b c : ℝ) ≤ (d c : ℝ) := by
    calc
      (g a b c : ℝ) = (g c a b : ℝ) := by rw [hsymm₂₃ a b c, hsymm₁₂ a c b]
      _ ≤ (d c : ℝ) := kron_le_degree_left hd hexpand hsymm₂₃ c a b
  exact le_min (le_min ha hb) hc

/-- Cauchy--Schwarz applied to the diagonal degree expansion. -/
theorem degree_fourth_le_card_mul_sum_kron_sq {d : ι → ℕ} {g : ι → ι → ι → ℕ}
    {N : ℕ}
    (hexpand : ∀ a b, ∑ c, (g a b c : ℝ) * (d c : ℝ) = (d a : ℝ) * (d b : ℝ))
    (hburnside : ∑ a, (d a : ℝ) ^ 2 = (N : ℝ)) (a : ι) :
    (d a : ℝ) ^ 4 ≤ (N : ℝ) * ∑ c, (g a a c : ℝ) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun c => (g a a c : ℝ)) (fun c => (d c : ℝ))
  rw [hexpand a a, hburnside] at hcs
  calc
    (d a : ℝ) ^ 4 = ((d a : ℝ) * (d a : ℝ)) ^ 2 := by ring
    _ ≤ (∑ c, (g a a c : ℝ) ^ 2) * (N : ℝ) := hcs
    _ = (N : ℝ) * ∑ c, (g a a c : ℝ) ^ 2 := mul_comm _ _

/-- Some diagonal Kronecker coefficient witnesses the lower bound in the paper.
This is the unscaled, squared form of `g ≥ (f^λ)^2 / √(|\Pp_n| n!)`. -/
theorem exists_degree_fourth_le_mul_kron_sq {d : ι → ℕ} {g : ι → ι → ι → ℕ}
    {N : ℕ} [Nonempty ι]
    (hN : 0 < N)
    (hexpand : ∀ a b, ∑ c, (g a b c : ℝ) * (d c : ℝ) = (d a : ℝ) * (d b : ℝ))
    (hburnside : ∑ a, (d a : ℝ) ^ 2 = (N : ℝ)) (a : ι) :
    ∃ c, (d a : ℝ) ^ 4 ≤
      ((Fintype.card ι : ℝ) * (N : ℝ)) * (g a a c : ℝ) ^ 2 := by
  have htotal := degree_fourth_le_card_mul_sum_kron_sq hexpand hburnside a
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let A : ℝ := (d a : ℝ) ^ 4 / ((Fintype.card ι : ℝ) * (N : ℝ))
  have hAvg : ∑ _c : ι, A ≤ ∑ c, (g a a c : ℝ) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hA : (Fintype.card ι : ℝ) * A = (d a : ℝ) ^ 4 / (N : ℝ) := by
      dsimp [A]
      field_simp
    rw [hA]
    apply (div_le_iff₀ hNr).2
    nlinarith
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := fun _ : ι => A) (g := fun c => (g a a c : ℝ) ^ 2)
    Finset.univ_nonempty hAvg
  refine ⟨c, ?_⟩
  change (d a : ℝ) ^ 4 / ((Fintype.card ι : ℝ) * (N : ℝ)) ≤
    (g a a c : ℝ) ^ 2 at hc
  have hc' := (div_le_iff₀ (mul_pos hcard hNr)).mp hc
  nlinarith

end MultiplicityBounds

section CharacterTable

open scoped Classical

/-- The real character-table input needed by the Kronecker calculation.
For symmetric groups all character values are real.  The last three fields are
precisely the product expansion, regular-character identity, and column
orthogonality; they are hypotheses on the table, not global axioms. -/
structure RealCharacterTable (G : Type*) [Group G] [Fintype G] where
  Index : Type*
  [fintypeIndex : Fintype Index]
  degree : Index → ℕ
  char : Index → G → ℝ
  coeff : Index → Index → Index → ℕ
  degree_pos : ∀ a, 0 < degree a
  char_one : ∀ a, char a 1 = (degree a : ℝ)
  coeff_eq : ∀ a b c, (coeff a b c : ℝ) =
    (Nat.card G : ℝ)⁻¹ * ∑ x : G, char a x * char b x * char c x
  product_expansion : ∀ a b x, char a x * char b x =
    ∑ c, (coeff a b c : ℝ) * char c x
  regular : ∀ x, ∑ a, (degree a : ℝ) * char a x =
    if x = 1 then (Nat.card G : ℝ) else 0
  column : ∀ x y, ∑ a, char a x * char a y =
    if IsConj x y then
      (Nat.card (MulAction.stabilizer (ConjAct G) x) : ℝ)
    else 0

namespace RealCharacterTable

variable {G : Type*} [Group G] [Fintype G]
variable (T : RealCharacterTable G)

local instance : Fintype T.Index := T.fintypeIndex

/-- The cardinality of the group is positive as a real number. -/
theorem groupCard_pos : (0 : ℝ) < (Nat.card G : ℝ) := by
  exact_mod_cast Nat.card_pos

/-- The degree of a character is nonzero over `ℝ`. -/
theorem degree_ne_zero (a : T.Index) : (T.degree a : ℝ) ≠ 0 := by
  have := T.degree_pos a
  positivity

/-- Kronecker coefficients are symmetric in all three indices. -/
theorem coeff_comm₁₂ (a b c : T.Index) : T.coeff a b c = T.coeff b a c := by
  apply Nat.cast_injective (R := ℝ)
  rw [T.coeff_eq, T.coeff_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem coeff_comm₂₃ (a b c : T.Index) : T.coeff a b c = T.coeff a c b := by
  apply Nat.cast_injective (R := ℝ)
  rw [T.coeff_eq, T.coeff_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Evaluating the product expansion at the identity gives the degree identity. -/
theorem weighted_degree (a b : T.Index) :
    ∑ c, (T.coeff a b c : ℝ) * (T.degree c : ℝ) =
      (T.degree a : ℝ) * (T.degree b : ℝ) := by
  have h := T.product_expansion a b 1
  rw [T.char_one, T.char_one] at h
  simpa only [T.char_one] using h.symm

/-- Burnside's identity follows from the regular character at the identity. -/
theorem burnside : ∑ a, (T.degree a : ℝ) ^ 2 = (Nat.card G : ℝ) := by
  have h := T.regular 1
  simp only [T.char_one, if_true] at h
  simpa only [pow_two] using h

/-- Maximal Kronecker coefficients are bounded by every participating degree. -/
theorem coeff_le_min_degree (a b c : T.Index) :
    (T.coeff a b c : ℝ) ≤
      min (min (T.degree a : ℝ) (T.degree b : ℝ)) (T.degree c : ℝ) := by
  exact kron_le_degree_min T.degree_pos T.weighted_degree T.coeff_comm₁₂
    T.coeff_comm₂₃ a b c

/-- The diagonal lower bound, in the squared form used before taking roots. -/
theorem exists_diagonal_lower_bound (a : T.Index) :
    ∃ c, (T.degree a : ℝ) ^ 4 ≤
      ((Fintype.card T.Index : ℝ) * (Nat.card G : ℝ)) *
        (T.coeff a a c : ℝ) ^ 2 := by
  have : Nonempty T.Index := ⟨a⟩
  exact exists_degree_fourth_le_mul_kron_sq (Nat.card_pos (α := G))
    T.weighted_degree T.burnside a

/-- The character sum occurring in the regular representation. -/
def regularSum (x : G) : ℝ := ∑ a, (T.degree a : ℝ) * T.char a x

/-- The character sum occurring in column orthogonality. -/
def columnSum (x y : G) : ℝ := ∑ a, T.char a x * T.char a y

private theorem sum3_mul {ι : Type*} [Fintype ι] (A B C : ι → ℝ) :
    (∑ i, A i) * (∑ j, B j) * (∑ k, C k) =
      ∑ i, ∑ j, ∑ k, A i * B j * C k := by
  calc
    _ = ∑ k, ∑ j, ∑ i, A i * B j * C k := by
      simp only [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ k, ∑ i, ∑ j, A i * B j * C k := by
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, A i * B j * C k := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, A i * B j * C k := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm

private theorem sum3_centered {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (R : ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, w a * w b * w c * (R a b c - 1) ^ 2) =
      (∑ a, ∑ b, ∑ c, w a * w b * w c * R a b c ^ 2) -
        (∑ a, ∑ b, ∑ c, 2 * (w a * w b * w c * R a b c)) +
        ∑ a, ∑ b, ∑ c, w a * w b * w c := by
  have hpoint (a b c : ι) :
      w a * w b * w c * (R a b c - 1) ^ 2 =
        w a * w b * w c * R a b c ^ 2 -
          2 * (w a * w b * w c * R a b c) + w a * w b * w c := by ring
  simp_rw [hpoint]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

private theorem sum4_swap {ι H : Type*} [Fintype ι] [Fintype H]
    (F : ι → ι → ι → H → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ x, F a b c x) =
      ∑ x, ∑ a, ∑ b, ∑ c, F a b c x := by
  calc
    _ = ∑ a, ∑ b, ∑ x, ∑ c, F a b c x := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = ∑ a, ∑ x, ∑ b, ∑ c, F a b c x := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem sum5_swap {ι H : Type*} [Fintype ι] [Fintype H]
    (F : ι → ι → ι → H → H → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ x, ∑ y, F a b c x y) =
      ∑ x, ∑ y, ∑ a, ∑ b, ∑ c, F a b c x y := by
  calc
    _ = ∑ x, ∑ a, ∑ b, ∑ c, ∑ y, F a b c x y :=
      sum4_swap (fun a b c x => ∑ y, F a b c x y)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      exact sum4_swap (fun a b c y => F a b c x y)

/-- Expanding every Kronecker coefficient as a character average. -/
theorem weighted_coefficient_sum :
    (∑ a, ∑ b, ∑ c, (T.degree a : ℝ) * (T.degree b : ℝ) *
      (T.degree c : ℝ) * (T.coeff a b c : ℝ)) =
      (Nat.card G : ℝ)⁻¹ * ∑ x, T.regularSum x ^ 3 := by
  simp_rw [T.coeff_eq]
  simp_rw [Finset.mul_sum]
  rw [sum4_swap]
  unfold regularSum
  apply Finset.sum_congr rfl
  intro x _
  rw [show (∑ a, (T.degree a : ℝ) * T.char a x) ^ 3 =
    ((∑ a, (T.degree a : ℝ) * T.char a x) *
      (∑ b, (T.degree b : ℝ) * T.char b x)) *
      (∑ c, (T.degree c : ℝ) * T.char c x) by ring, sum3_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- The Parseval sum of squared Kronecker coefficients, before using column
orthogonality. -/
theorem coefficient_sq_sum :
    (∑ a, ∑ b, ∑ c, (T.coeff a b c : ℝ) ^ 2) =
      (Nat.card G : ℝ)⁻¹ ^ 2 * ∑ x, ∑ y, T.columnSum x y ^ 3 := by
  simp_rw [pow_two, T.coeff_eq]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [sum5_swap]
  unfold columnSum
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [show (∑ a, T.char a x * T.char a y) ^ 3 =
    ((∑ a, T.char a x * T.char a y) * (∑ b, T.char b x * T.char b y)) *
      (∑ c, T.char c x * T.char c y) by ring, sum3_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- The reduced form of the first Plancherel moment of the normalized
Kronecker ratio. -/
noncomputable def firstMoment : ℝ :=
  (Nat.card G : ℝ)⁻¹ ^ 2 *
    ∑ a, ∑ b, ∑ c, (T.degree a : ℝ) * (T.degree b : ℝ) *
      (T.degree c : ℝ) * (T.coeff a b c : ℝ)

/-- The reduced form of the second Plancherel moment. -/
noncomputable def secondMoment : ℝ :=
  (Nat.card G : ℝ)⁻¹ * ∑ a, ∑ b, ∑ c, (T.coeff a b c : ℝ) ^ 2

/-- The regular-character identity evaluates the first moment exactly. -/
theorem firstMoment_eq_one : T.firstMoment = 1 := by
  unfold firstMoment
  rw [T.weighted_coefficient_sum]
  have hreg : ∑ x, T.regularSum x ^ 3 = (Nat.card G : ℝ) ^ 3 := by
    unfold regularSum
    simp_rw [T.regular]
    simp
  rw [hreg]
  have hN : (Nat.card G : ℝ) ≠ 0 := ne_of_gt (groupCard_pos (G := G))
  field_simp

/-- Column orthogonality, before grouping conjugate pairs, evaluates the second
moment exactly. -/
theorem secondMoment_eq_pair_sum : T.secondMoment =
    (Nat.card G : ℝ)⁻¹ ^ 3 * ∑ x, ∑ y, T.columnSum x y ^ 3 := by
  unfold secondMoment
  rw [T.coefficient_sq_sum]
  ring

/-- The centralizer cardinality as a real number. -/
noncomputable def centralizerSize (x : G) : ℝ :=
  (Nat.card (MulAction.stabilizer (ConjAct G) x) : ℝ)

theorem columnSum_eq (x y : G) : T.columnSum x y =
    if IsConj x y then (centralizerSize (G := G)) x else 0 := by
  exact T.column x y

theorem secondMoment_eq_conjugacy_pair : T.secondMoment =
    (Nat.card G : ℝ)⁻¹ ^ 3 * ∑ x, ∑ y,
      if IsConj x y then (centralizerSize (G := G)) x ^ 3 else 0 := by
  rw [T.secondMoment_eq_pair_sum]
  apply congrArg ((Nat.card G : ℝ)⁻¹ ^ 3 * ·)
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [T.columnSum_eq]
  split_ifs <;> simp

/-- Plancherel probability of an irreducible character. -/
noncomputable def plancherelWeight (a : T.Index) : ℝ :=
  (T.degree a : ℝ) ^ 2 / (Nat.card G : ℝ)

/-- The normalized Kronecker coefficient `N! g / (f^λ f^μ f^ν)`, with `Nat.card G`
in place of `n!`. -/
noncomputable def ratio (a b c : T.Index) : ℝ :=
  (Nat.card G : ℝ) * (T.coeff a b c : ℝ) /
    ((T.degree a : ℝ) * (T.degree b : ℝ) * (T.degree c : ℝ))

/-- Independent Plancherel expectation of the normalized ratio. -/
noncomputable def ratioExpectation : ℝ :=
  ∑ a, ∑ b, ∑ c, T.plancherelWeight a * T.plancherelWeight b *
    T.plancherelWeight c * T.ratio a b c

/-- Independent Plancherel expectation of the squared normalized ratio. -/
noncomputable def ratioSqExpectation : ℝ :=
  ∑ a, ∑ b, ∑ c, T.plancherelWeight a * T.plancherelWeight b *
    T.plancherelWeight c * T.ratio a b c ^ 2

/-- First absolute deviation of the normalized ratio from one. -/
noncomputable def absRatioDeviation : ℝ :=
  ∑ a, ∑ b, ∑ c, T.plancherelWeight a * T.plancherelWeight b *
    T.plancherelWeight c * |T.ratio a b c - 1|

/-- Second deviation of the normalized ratio from one. -/
noncomputable def ratioCenteredSqExpectation : ℝ :=
  ∑ a, ∑ b, ∑ c, T.plancherelWeight a * T.plancherelWeight b *
    T.plancherelWeight c * (T.ratio a b c - 1) ^ 2

@[simp] theorem plancherelWeight_nonneg (a : T.Index) :
    0 ≤ T.plancherelWeight a := by
  unfold plancherelWeight
  positivity

theorem sum_plancherelWeight : ∑ a, T.plancherelWeight a = 1 := by
  unfold plancherelWeight
  rw [← Finset.sum_div, T.burnside, div_self (ne_of_gt (groupCard_pos (G := G)))]

theorem sum_plancherelWeight3 :
    (∑ a, ∑ b, ∑ c, T.plancherelWeight a * T.plancherelWeight b *
      T.plancherelWeight c) = 1 := by
  rw [← sum3_mul, T.sum_plancherelWeight]
  norm_num

private theorem weight_mul_ratio (a b c : T.Index) :
    T.plancherelWeight a * T.plancherelWeight b * T.plancherelWeight c *
        T.ratio a b c =
      (Nat.card G : ℝ)⁻¹ ^ 2 * ((T.degree a : ℝ) * (T.degree b : ℝ) *
        (T.degree c : ℝ) * (T.coeff a b c : ℝ)) := by
  have ha := T.degree_ne_zero a
  have hb := T.degree_ne_zero b
  have hc := T.degree_ne_zero c
  have hN : (Nat.card G : ℝ) ≠ 0 := ne_of_gt (groupCard_pos (G := G))
  unfold plancherelWeight ratio
  field_simp

private theorem weight_mul_ratio_sq (a b c : T.Index) :
    T.plancherelWeight a * T.plancherelWeight b * T.plancherelWeight c *
        T.ratio a b c ^ 2 =
      (Nat.card G : ℝ)⁻¹ * (T.coeff a b c : ℝ) ^ 2 := by
  have ha := T.degree_ne_zero a
  have hb := T.degree_ne_zero b
  have hc := T.degree_ne_zero c
  have hN : (Nat.card G : ℝ) ≠ 0 := ne_of_gt (groupCard_pos (G := G))
  unfold plancherelWeight ratio
  field_simp

theorem ratioExpectation_eq_firstMoment : T.ratioExpectation = T.firstMoment := by
  unfold ratioExpectation firstMoment
  simp_rw [weight_mul_ratio]
  simp only [Finset.mul_sum]

theorem ratioSqExpectation_eq_secondMoment :
    T.ratioSqExpectation = T.secondMoment := by
  unfold ratioSqExpectation secondMoment
  simp_rw [weight_mul_ratio_sq]
  simp only [Finset.mul_sum]

@[simp] theorem ratioExpectation_eq_one : T.ratioExpectation = 1 := by
  rw [T.ratioExpectation_eq_firstMoment, T.firstMoment_eq_one]

theorem ratioCenteredSqExpectation_expand : T.ratioCenteredSqExpectation =
    T.ratioSqExpectation - 2 * T.ratioExpectation + 1 := by
  unfold ratioCenteredSqExpectation ratioSqExpectation ratioExpectation
  rw [sum3_centered]
  have h2 : (∑ a, ∑ b, ∑ c, 2 * (T.plancherelWeight a * T.plancherelWeight b *
      T.plancherelWeight c * T.ratio a b c)) =
      2 * ∑ a, ∑ b, ∑ c, T.plancherelWeight a * T.plancherelWeight b *
        T.plancherelWeight c * T.ratio a b c := by
    simp only [Finset.mul_sum]
  rw [h2, T.sum_plancherelWeight3]

/-- Since the first moment is one, the centered second moment is exactly the
second moment minus one. -/
theorem ratioCenteredSqExpectation_eq_secondMoment_sub_one :
    T.ratioCenteredSqExpectation = T.secondMoment - 1 := by
  rw [T.ratioCenteredSqExpectation_expand, T.ratioSqExpectation_eq_secondMoment,
    T.ratioExpectation_eq_one]
  ring

@[simp] theorem ratioCenteredSqExpectation_nonneg :
    0 ≤ T.ratioCenteredSqExpectation := by
  unfold ratioCenteredSqExpectation
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  apply Finset.sum_nonneg
  intro c _
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (T.plancherelWeight_nonneg a)
      (T.plancherelWeight_nonneg b)) (T.plancherelWeight_nonneg c)) (sq_nonneg _)

theorem one_le_secondMoment : 1 ≤ T.secondMoment := by
  have hnonneg := T.ratioCenteredSqExpectation_nonneg
  rw [T.ratioCenteredSqExpectation_eq_secondMoment_sub_one] at hnonneg
  linarith

theorem secondMoment_pos : 0 < T.secondMoment :=
  lt_of_lt_of_le zero_lt_one T.one_le_secondMoment

end RealCharacterTable

end CharacterTable

end LargestTypicalDegrees
