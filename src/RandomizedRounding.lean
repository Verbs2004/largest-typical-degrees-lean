import Mathlib

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees.RandomizedRounding

/-- A probability law on a finite box of integers.  The real-valued weights
make the algebraic identities below easy to use with randomized rounding. -/
structure BoundedLaw where
  radius : ℕ
  mass : ℤ → ℝ
  mass_nonneg : ∀ z, 0 ≤ mass z
  mass_eq_zero : ∀ z ∉ Icc (-(radius : ℤ)) (radius : ℤ), mass z = 0
  mass_sum : ∑ z ∈ Icc (-(radius : ℤ)) (radius : ℤ), mass z = 1

/-- The box on which a bounded law is supported. -/
noncomputable def lawBox (N : ℕ) : Finset ℤ := Icc (-(N : ℤ)) (N : ℤ)

@[simp] theorem mem_lawBox {N : ℕ} {z : ℤ} :
    z ∈ lawBox N ↔ (-(N : ℤ) ≤ z ∧ z ≤ (N : ℤ)) := by
  simp [lawBox]

theorem mem_lawBox_natAbs (z : ℤ) : z ∈ lawBox z.natAbs := by
  rw [mem_lawBox]
  constructor
  · rw [Int.natCast_natAbs]
    exact neg_abs_le z
  · exact Int.le_natAbs

theorem lawBox_mono {N M : ℕ} (h : N ≤ M) : lawBox N ⊆ lawBox M := by
  intro z hz
  rw [mem_lawBox] at hz ⊢
  have hNM : (N : ℤ) ≤ (M : ℤ) := by exact_mod_cast h
  omega

/-- The indicator that `i` lies strictly below an integer `z`. -/
def tail (z i : ℤ) : ℝ := if i < z then 1 else 0

/-- The vacuum Maya profile. -/
def vacuum (i : ℤ) : ℝ := tail 0 i

/-- Expectation with respect to a bounded integer law. -/
noncomputable def expect (L : BoundedLaw) (f : ℤ → ℝ) : ℝ :=
  ∑ z ∈ lawBox L.radius, L.mass z * f z

/-- The tail profile of an integer random variable. -/
noncomputable def profile (L : BoundedLaw) (i : ℤ) : ℝ :=
  expect L (fun z => tail z i)

@[simp] theorem expect_const (L : BoundedLaw) (c : ℝ) :
    expect L (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul]
  change (∑ z ∈ Icc (-(L.radius : ℤ)) (L.radius : ℤ), L.mass z) * c = c
  rw [L.mass_sum, one_mul]

theorem expect_nonneg (L : BoundedLaw) {f : ℤ → ℝ} (hf : ∀ z, 0 ≤ f z) :
    0 ≤ expect L f := by
  unfold expect
  exact Finset.sum_nonneg fun z _ => mul_nonneg (L.mass_nonneg z) (hf z)

theorem expect_le_one (L : BoundedLaw) {f : ℤ → ℝ}
    (hf : ∀ z, f z ≤ 1) : expect L f ≤ 1 := by
  calc
    expect L f ≤ expect L (fun _ => 1) := by
      unfold expect
      exact Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (hf z) (L.mass_nonneg z)
    _ = 1 := expect_const L 1

theorem profile_nonneg (L : BoundedLaw) (i : ℤ) : 0 ≤ profile L i := by
  apply expect_nonneg
  intro z
  simp only [tail]
  split_ifs <;> norm_num

theorem profile_le_one (L : BoundedLaw) (i : ℤ) : profile L i ≤ 1 := by
  apply expect_le_one
  intro z
  simp only [tail]
  split_ifs <;> norm_num

theorem profile_eq_zero_of_ge (L : BoundedLaw) {i : ℤ}
    (hi : (L.radius : ℤ) ≤ i) : profile L i = 0 := by
  unfold profile expect
  apply Finset.sum_eq_zero
  intro z hz
  rw [mem_lawBox] at hz
  simp [tail, show ¬ i < z by omega]

theorem profile_eq_one_of_lt (L : BoundedLaw) {i : ℤ}
    (hi : i < -(L.radius : ℤ)) : profile L i = 1 := by
  unfold profile expect
  calc
    (∑ z ∈ lawBox L.radius, L.mass z * tail z i) =
        ∑ z ∈ lawBox L.radius, L.mass z := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [mem_lawBox] at hz
      simp [tail, show i < z by omega]
    _ = 1 := L.mass_sum

/-- One positive integer step adds the indicator at the new right endpoint. -/
theorem tail_nat_succ (n : ℕ) (i : ℤ) :
    tail ((n + 1 : ℕ) : ℤ) i = tail (n : ℤ) i + if i = (n : ℤ) then 1 else 0 := by
  simp only [tail]
  push_cast
  split_ifs <;> norm_num <;> omega

/-- One negative integer step removes the indicator at the new left endpoint. -/
theorem tail_neg_nat_succ (n : ℕ) (i : ℤ) :
    tail (-((n + 1 : ℕ) : ℤ)) i =
      tail (-(n : ℤ)) i - if i = -((n + 1 : ℕ) : ℤ) then 1 else 0 := by
  simp only [tail]
  push_cast
  split_ifs <;> norm_num <;> omega

/-- Charge of a deterministic nonnegative integer tail. -/
theorem sum_tail_charge_ofNat (N n : ℕ) (hn : n ≤ N) :
    ∑ i ∈ lawBox N, (tail (n : ℤ) i - vacuum i) = (n : ℝ) := by
  induction n with
  | zero => simp [tail, vacuum]
  | succ n ih =>
      have hn' : n ≤ N := Nat.le_of_succ_le hn
      have hmem : (n : ℤ) ∈ lawBox N := by
        rw [mem_lawBox]
        constructor <;> omega
      simp_rw [tail_nat_succ]
      simp_rw [show ∀ i : ℤ,
          tail (n : ℤ) i + (if i = (n : ℤ) then 1 else 0) - vacuum i =
            (tail (n : ℤ) i - vacuum i) +
              (if i = (n : ℤ) then 1 else 0) from fun i => by ring]
      rw [Finset.sum_add_distrib, ih hn']
      have hs : (∑ x ∈ lawBox N, if x = (n : ℤ) then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_ite_eq']
        exact if_pos hmem
      rw [hs]
      push_cast
      ring

/-- Charge of a deterministic nonpositive integer tail. -/
theorem sum_tail_charge_neg_nat (N n : ℕ) (hn : n ≤ N) :
    ∑ i ∈ lawBox N, (tail (-(n : ℤ)) i - vacuum i) = -(n : ℝ) := by
  induction n with
  | zero => simp [tail, vacuum]
  | succ n ih =>
      have hn' : n ≤ N := Nat.le_of_succ_le hn
      have hmem : -((n + 1 : ℕ) : ℤ) ∈ lawBox N := by
        rw [mem_lawBox]
        constructor <;> omega
      simp_rw [tail_neg_nat_succ]
      simp_rw [show ∀ i : ℤ,
          tail (-(n : ℤ)) i -
              (if i = -((n + 1 : ℕ) : ℤ) then 1 else 0) - vacuum i =
            (tail (-(n : ℤ)) i - vacuum i) -
              (if i = -((n + 1 : ℕ) : ℤ) then 1 else 0) from fun i => by ring]
      rw [Finset.sum_sub_distrib, ih hn']
      have hs : (∑ x ∈ lawBox N,
          if x = -((n + 1 : ℕ) : ℤ) then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_ite_eq']
        exact if_pos hmem
      rw [hs]
      push_cast
      ring

/-- The exact net-charge identity for every deterministic integer tail. -/
theorem sum_tail_charge (N : ℕ) (z : ℤ) (hz : z ∈ lawBox N) :
    ∑ i ∈ lawBox N, (tail z i - vacuum i) = (z : ℝ) := by
  cases z with
  | ofNat n =>
      apply sum_tail_charge_ofNat
      rw [mem_lawBox] at hz
      exact_mod_cast (show (n : ℤ) ≤ (N : ℤ) by simpa using hz.2)
  | negSucc n =>
      rw [Int.negSucc_eq]
      have h := sum_tail_charge_neg_nat N (n + 1) (by
        rw [mem_lawBox, Int.negSucc_eq] at hz
        exact_mod_cast (show n + 1 ≤ N by omega))
      simpa using h


/-- The weighted area of a deterministic nonnegative integer tail. -/
theorem sum_tail_area_ofNat (N n : ℕ) (hn : n ≤ N) :
    ∑ i ∈ lawBox N, ((i : ℝ) + 1 / 2) * (tail (n : ℤ) i - vacuum i) =
      (n : ℝ) ^ 2 / 2 := by
  induction n with
  | zero => simp [tail, vacuum]
  | succ n ih =>
      have hn' : n ≤ N := Nat.le_of_succ_le hn
      have hmem : (n : ℤ) ∈ lawBox N := by
        rw [mem_lawBox]
        constructor <;> omega
      have hstep (i : ℤ) :
          ((i : ℝ) + 1 / 2) * (tail ((n + 1 : ℕ) : ℤ) i - vacuum i) =
            ((i : ℝ) + 1 / 2) * (tail (n : ℤ) i - vacuum i) +
              if i = (n : ℤ) then (n : ℝ) + 1 / 2 else 0 := by
        rw [tail_nat_succ]
        by_cases hi : i = (n : ℤ)
        · subst i
          simp [tail, vacuum, show ¬ (n : ℤ) < 0 by omega]
        · simp only [hi, if_false]
          ring
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, ih hn']
      have hs : (∑ x ∈ lawBox N,
          if x = (n : ℤ) then (n : ℝ) + 1 / 2 else 0) = (n : ℝ) + 1 / 2 := by
        rw [Finset.sum_ite_eq']
        exact if_pos hmem
      rw [hs]
      push_cast
      ring

/-- The weighted area of a deterministic nonpositive integer tail. -/
theorem sum_tail_area_neg_nat (N n : ℕ) (hn : n ≤ N) :
    ∑ i ∈ lawBox N, ((i : ℝ) + 1 / 2) * (tail (-(n : ℤ)) i - vacuum i) =
      (n : ℝ) ^ 2 / 2 := by
  induction n with
  | zero => simp [tail, vacuum]
  | succ n ih =>
      have hn' : n ≤ N := Nat.le_of_succ_le hn
      have hmem : -((n + 1 : ℕ) : ℤ) ∈ lawBox N := by
        rw [mem_lawBox]
        constructor <;> omega
      have hstep (i : ℤ) :
          ((i : ℝ) + 1 / 2) * (tail (-((n + 1 : ℕ) : ℤ)) i - vacuum i) =
            ((i : ℝ) + 1 / 2) * (tail (-(n : ℤ)) i - vacuum i) +
              if i = -((n + 1 : ℕ) : ℤ) then (n : ℝ) + 1 / 2 else 0 := by
        rw [tail_neg_nat_succ]
        by_cases hi : i = -((n + 1 : ℕ) : ℤ)
        · subst i
          simp only [if_true]
          push_cast
          ring
        · simp only [hi, if_false]
          ring
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, ih hn']
      have hs : (∑ x ∈ lawBox N,
          if x = -((n + 1 : ℕ) : ℤ) then (n : ℝ) + 1 / 2 else 0) =
            (n : ℝ) + 1 / 2 := by
        rw [Finset.sum_ite_eq']
        exact if_pos hmem
      rw [hs]
      push_cast
      ring

/-- The exact area identity for every deterministic integer tail. -/
theorem sum_tail_area (N : ℕ) (z : ℤ) (hz : z ∈ lawBox N) :
    ∑ i ∈ lawBox N, ((i : ℝ) + 1 / 2) * (tail z i - vacuum i) =
      (z : ℝ) ^ 2 / 2 := by
  cases z with
  | ofNat n =>
      apply sum_tail_area_ofNat
      rw [mem_lawBox] at hz
      exact_mod_cast (show (n : ℤ) ≤ (N : ℤ) by simpa using hz.2)
  | negSucc n =>
      rw [Int.negSucc_eq]
      have h := sum_tail_area_neg_nat N (n + 1) (by
        rw [mem_lawBox, Int.negSucc_eq] at hz
        exact_mod_cast (show n + 1 ≤ N by omega))
      convert h using 1 <;> push_cast <;> ring

theorem expect_sub_const (L : BoundedLaw) (f : ℤ → ℝ) (c : ℝ) :
    expect L f - c = ∑ z ∈ lawBox L.radius, L.mass z * (f z - c) := by
  unfold expect
  calc
    (∑ z ∈ lawBox L.radius, L.mass z * f z) - c =
        (∑ z ∈ lawBox L.radius, L.mass z * f z) -
          ∑ z ∈ lawBox L.radius, L.mass z * c := by
      congr 1
      symm
      rw [← Finset.sum_mul]
      change (∑ z ∈ Icc (-(L.radius : ℤ)) (L.radius : ℤ), L.mass z) * c = c
      rw [L.mass_sum, one_mul]
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      ring

/-- Swap a finite profile moment with the expectation defining the profile. -/
theorem sum_profile_moment (L : BoundedLaw) (g : ℤ → ℝ) :
    ∑ i ∈ lawBox L.radius, g i * (profile L i - vacuum i) =
      expect L (fun z => ∑ i ∈ lawBox L.radius, g i * (tail z i - vacuum i)) := by
  unfold profile
  simp_rw [expect_sub_const]
  unfold expect
  calc
    (∑ i ∈ lawBox L.radius, g i *
        ∑ z ∈ lawBox L.radius, L.mass z * (tail z i - vacuum i)) =
        ∑ i ∈ lawBox L.radius, ∑ z ∈ lawBox L.radius,
          L.mass z * (g i * (tail z i - vacuum i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z hz
      ring
    _ = ∑ z ∈ lawBox L.radius, ∑ i ∈ lawBox L.radius,
          L.mass z * (g i * (tail z i - vacuum i)) := Finset.sum_comm
    _ = ∑ z ∈ lawBox L.radius, L.mass z *
          ∑ i ∈ lawBox L.radius, g i * (tail z i - vacuum i) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [Finset.mul_sum]

/-- Net charge is the expectation of the integer random variable. -/
theorem sum_profile_charge (L : BoundedLaw) :
    ∑ i ∈ lawBox L.radius, (profile L i - vacuum i) =
      expect L (fun z => (z : ℝ)) := by
  have h := sum_profile_moment L (fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  unfold expect
  apply Finset.sum_congr rfl
  intro z hz
  change L.mass z * (∑ i ∈ lawBox L.radius, (tail z i - vacuum i)) =
    L.mass z * (z : ℝ)
  rw [sum_tail_charge L.radius z hz]

/-- The reference-area identity: the weighted profile moment is half the
second moment of the integer random variable. -/
theorem sum_profile_area (L : BoundedLaw) :
    ∑ i ∈ lawBox L.radius, ((i : ℝ) + 1 / 2) * (profile L i - vacuum i) =
      expect L (fun z => (z : ℝ) ^ 2 / 2) := by
  rw [sum_profile_moment]
  unfold expect
  apply Finset.sum_congr rfl
  intro z hz
  change L.mass z *
      (∑ i ∈ lawBox L.radius, ((i : ℝ) + 1 / 2) * (tail z i - vacuum i)) =
    L.mass z * ((z : ℝ) ^ 2 / 2)
  rw [sum_tail_area L.radius z hz]



/-- The nonnegative part of an integer, cast to the reals. -/
def intPos (a : ℤ) : ℝ := (a.toNat : ℝ)

theorem intPos_of_nonneg {a : ℤ} (ha : 0 ≤ a) : intPos a = (a : ℝ) := by
  unfold intPos
  exact_mod_cast (Int.toNat_of_nonneg ha)

theorem intPos_of_nonpos {a : ℤ} (ha : a ≤ 0) : intPos a = 0 := by
  simp [intPos, Int.toNat_of_nonpos ha]

theorem intPos_eq_max (a : ℤ) : intPos a = max (a : ℝ) 0 := by
  by_cases ha : 0 ≤ a
  · rw [intPos_of_nonneg ha, max_eq_left]
    exact_mod_cast ha
  · have ha' : a ≤ 0 := le_of_not_ge ha
    rw [intPos_of_nonpos ha', max_eq_right]
    exact_mod_cast ha'

/-- For a fixed pair `z,z'`, the number of sites `j` with `z' ≤ j` and
`j+h < z` is exactly `(z-z'-h)₊`. -/
theorem sum_tail_pair (N : ℕ) {z z' : ℤ} (hz : z ∈ lawBox N)
    (hz' : z' ∈ lawBox N) (h : ℕ) :
    ∑ j ∈ lawBox N, tail z (j + (h : ℤ)) * (1 - tail z' j) =
      intPos (z - z' - (h : ℤ)) := by
  let s : Finset ℤ := Icc z' (z - (h : ℤ) - 1)
  have hs : s ⊆ lawBox N := by
    intro j hj
    rw [mem_lawBox] at hz hz' ⊢
    have hj' : z' ≤ j ∧ j ≤ z - (h : ℤ) - 1 := by simpa [s] using hj
    omega
  calc
    (∑ j ∈ lawBox N, tail z (j + (h : ℤ)) * (1 - tail z' j)) =
        ∑ j ∈ s, tail z (j + (h : ℤ)) * (1 - tail z' j) := by
      symm
      apply Finset.sum_subset hs
      intro j hjbox hj
      have hj' : ¬ (z' ≤ j ∧ j ≤ z - (h : ℤ) - 1) := by
        simpa [s] using hj
      by_cases hlo : z' ≤ j
      · have hhi : ¬ j ≤ z - (h : ℤ) - 1 := by
          intro hle
          exact hj' ⟨hlo, hle⟩
        simp [tail, show ¬ j + (h : ℤ) < z by omega,
          show ¬ j < z' by omega]
      · simp [tail, show j < z' by omega]
    _ = ∑ j ∈ s, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : z' ≤ j ∧ j ≤ z - (h : ℤ) - 1 := by simpa [s] using hj
      simp [tail, show j + (h : ℤ) < z by omega,
        show ¬ j < z' by omega]
    _ = intPos (z - z' - (h : ℤ)) := by
      simp [s, intPos, Int.card_Icc]
      omega



theorem expect_sub (L : BoundedLaw) (f g : ℤ → ℝ) :
    expect L (fun z => f z - g z) = expect L f - expect L g := by
  unfold expect
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  ring

theorem one_sub_profile (L : BoundedLaw) (i : ℤ) :
    1 - profile L i = expect L (fun z => 1 - tail z i) := by
  rw [expect_sub, expect_const]
  rfl

/-- Expectation over two independent copies of a bounded law. -/
noncomputable def pairExpect (L : BoundedLaw) (F : ℤ → ℤ → ℝ) : ℝ :=
  ∑ z ∈ lawBox L.radius, ∑ z' ∈ lawBox L.radius,
    L.mass z * L.mass z' * F z z'

theorem pairExpect_add (L : BoundedLaw) (F G : ℤ → ℤ → ℝ) :
    pairExpect L (fun z z' => F z z' + G z z') =
      pairExpect L F + pairExpect L G := by
  unfold pairExpect
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- The particle--hole sum at lag `h`, before using symmetry. -/
theorem sum_profile_lag_eq_pairExpect (L : BoundedLaw) (h : ℕ) :
    ∑ j ∈ lawBox L.radius, profile L (j + (h : ℤ)) * (1 - profile L j) =
      pairExpect L (fun z z' => intPos (z - z' - (h : ℤ))) := by
  simp_rw [one_sub_profile]
  unfold profile expect pairExpect
  simp_rw [Finset.sum_mul_sum]
  calc
    (∑ j ∈ lawBox L.radius, ∑ z ∈ lawBox L.radius,
        ∑ z' ∈ lawBox L.radius,
          (L.mass z * tail z (j + (h : ℤ))) *
            (L.mass z' * (1 - tail z' j))) =
        ∑ z ∈ lawBox L.radius, ∑ j ∈ lawBox L.radius,
          ∑ z' ∈ lawBox L.radius,
            (L.mass z * tail z (j + (h : ℤ))) *
              (L.mass z' * (1 - tail z' j)) := Finset.sum_comm
    _ = ∑ z ∈ lawBox L.radius, ∑ z' ∈ lawBox L.radius,
          ∑ j ∈ lawBox L.radius,
            (L.mass z * tail z (j + (h : ℤ))) *
              (L.mass z' * (1 - tail z' j)) := by
      apply Finset.sum_congr rfl
      intro z hz
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro z' hz'
      calc
        (∑ j ∈ lawBox L.radius,
            (L.mass z * tail z (j + (h : ℤ))) *
              (L.mass z' * (1 - tail z' j))) =
            L.mass z * L.mass z' *
              ∑ j ∈ lawBox L.radius,
                tail z (j + (h : ℤ)) * (1 - tail z' j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = _ := by rw [sum_tail_pair L.radius hz hz' h]

/-- Symmetry of a bounded integer law under negation. -/
def Symmetric (L : BoundedLaw) : Prop := ∀ z, L.mass (-z) = L.mass z

theorem sum_mass_neg (L : BoundedLaw) (hsym : Symmetric L) (F : ℤ → ℝ) :
    ∑ z ∈ lawBox L.radius, L.mass z * F (-z) =
      ∑ z ∈ lawBox L.radius, L.mass z * F z := by
  apply Finset.sum_equiv (Equiv.neg ℤ)
  · intro z
    simp only [mem_lawBox, Equiv.neg_apply]
    constructor <;> intro h <;> omega
  · intro z hz
    simp only [Equiv.neg_apply]
    rw [hsym z]

theorem pairExpect_neg (L : BoundedLaw) (hsym : Symmetric L) (F : ℤ → ℤ → ℝ) :
    pairExpect L (fun z z' => F (-z) (-z')) = pairExpect L F := by
  unfold pairExpect
  calc
    (∑ z ∈ lawBox L.radius, ∑ z' ∈ lawBox L.radius,
        L.mass z * L.mass z' * F (-z) (-z')) =
        ∑ z ∈ lawBox L.radius, L.mass z *
          ∑ z' ∈ lawBox L.radius, L.mass z' * F (-z) (-z') := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z' hz'
      ring
    _ = ∑ z ∈ lawBox L.radius, L.mass z *
          ∑ z' ∈ lawBox L.radius, L.mass z' * F (-z) z' := by
      apply Finset.sum_congr rfl
      intro z hz
      congr 1
      exact sum_mass_neg L hsym (fun z' => F (-z) z')
    _ = ∑ z ∈ lawBox L.radius, L.mass z *
          ∑ z' ∈ lawBox L.radius, L.mass z' * F z z' :=
      sum_mass_neg L hsym
        (fun z => ∑ z' ∈ lawBox L.radius, L.mass z' * F z z')
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z' hz'
      ring

theorem intPos_add_neg_sub (a : ℤ) (h : ℕ) :
    intPos (a - (h : ℤ)) + intPos (-a - (h : ℤ)) =
      intPos (|a| - (h : ℤ)) := by
  by_cases ha : 0 ≤ a
  · have hna : -a - (h : ℤ) ≤ 0 := by omega
    rw [intPos_of_nonpos hna, add_zero, abs_of_nonneg ha]
  · have ha' : a ≤ 0 := le_of_not_ge ha
    have hah : a - (h : ℤ) ≤ 0 := by omega
    rw [intPos_of_nonpos hah, zero_add, abs_of_nonpos ha']

/-- For a symmetric law, the lag sum is half the positive-part moment of the
absolute difference of two independent copies. -/
theorem sum_profile_lag (L : BoundedLaw) (hsym : Symmetric L) (h : ℕ) :
    ∑ j ∈ lawBox L.radius, profile L (j + (h : ℤ)) * (1 - profile L j) =
      (1 / 2 : ℝ) * pairExpect L (fun z z' => intPos (|z - z'| - (h : ℤ))) := by
  rw [sum_profile_lag_eq_pairExpect]
  have hneg := pairExpect_neg L hsym (fun z z' => intPos (z - z' - (h : ℤ)))
  have hneg' : pairExpect L (fun z z' => intPos (-(z - z') - (h : ℤ))) =
      pairExpect L (fun z z' => intPos (z - z' - (h : ℤ))) := by
    have hpoint (z z' : ℤ) : -z - -z' - (h : ℤ) = -(z - z') - (h : ℤ) := by
      ring
    simp_rw [hpoint] at hneg
    exact hneg
  have habs : pairExpect L (fun z z' => intPos (|z - z'| - (h : ℤ))) =
      pairExpect L (fun z z' => intPos (z - z' - (h : ℤ))) +
        pairExpect L (fun z z' => intPos (-(z - z') - (h : ℤ))) := by
    rw [← pairExpect_add]
    unfold pairExpect
    apply Finset.sum_congr rfl
    intro z hz
    apply Finset.sum_congr rfl
    intro z' hz'
    dsimp only
    rw [← intPos_add_neg_sub (z - z') h]
  rw [hneg'] at habs
  linarith



theorem expect_id_eq_zero (L : BoundedLaw) (hsym : Symmetric L) :
    expect L (fun z => (z : ℝ)) = 0 := by
  have h := sum_mass_neg L hsym (fun z => (z : ℝ))
  simp_rw [Int.cast_neg, mul_neg, Finset.sum_neg_distrib] at h
  unfold expect
  linarith

theorem tail_neg_reflect (z i : ℤ) : tail (-z) (-1 - i) = 1 - tail z i := by
  simp only [tail]
  split_ifs <;> norm_num <;> omega

/-- Reflection of the tail profile around the vacuum interface. -/
theorem profile_reflect (L : BoundedLaw) (hsym : Symmetric L) (i : ℤ) :
    profile L (-1 - i) = 1 - profile L i := by
  calc
    profile L (-1 - i) = expect L (fun z => tail (-z) (-1 - i)) := by
      unfold profile expect
      symm
      exact sum_mass_neg L hsym (fun z => tail z (-1 - i))
    _ = expect L (fun z => 1 - tail z i) := by
      unfold expect
      apply Finset.sum_congr rfl
      intro z hz
      dsimp only
      rw [tail_neg_reflect]
    _ = 1 - profile L i := (one_sub_profile L i).symm

theorem intPos_abs (a : ℤ) : intPos |a| = |(a : ℝ)| := by
  rw [intPos_of_nonneg (abs_nonneg a), Int.cast_abs]

/-- At lag zero, the particle--hole sum is half the expected absolute
difference of two independent copies. -/
theorem sum_profile_variance (L : BoundedLaw) (hsym : Symmetric L) :
    ∑ j ∈ lawBox L.radius, profile L j * (1 - profile L j) =
      (1 / 2 : ℝ) * pairExpect L (fun z z' => |(z - z' : ℤ)|) := by
  have h := sum_profile_lag L hsym 0
  simp only [Nat.cast_zero, add_zero, sub_zero] at h
  rw [h]
  congr 1
  unfold pairExpect
  apply Finset.sum_congr rfl
  intro z hz
  apply Finset.sum_congr rfl
  intro z' hz'
  dsimp only
  rw [intPos_abs]



/-- A box containing both adjacent integers to `x`. -/
noncomputable def roundRadius (x : ℝ) : ℕ :=
  max (⌊x⌋.natAbs) ((⌊x⌋ + 1).natAbs)

/-- The mean-preserving two-point mass at `floor x` and `floor x + 1`. -/
noncomputable def roundMass (x : ℝ) (z : ℤ) : ℝ :=
  if z = ⌊x⌋ then 1 - Int.fract x
  else if z = ⌊x⌋ + 1 then Int.fract x else 0

theorem floor_mem_roundBox (x : ℝ) : ⌊x⌋ ∈ lawBox (roundRadius x) := by
  apply lawBox_mono (Nat.le_max_left _ _)
  exact mem_lawBox_natAbs ⌊x⌋

theorem floor_succ_mem_roundBox (x : ℝ) : ⌊x⌋ + 1 ∈ lawBox (roundRadius x) := by
  apply lawBox_mono (Nat.le_max_right _ _)
  exact mem_lawBox_natAbs (⌊x⌋ + 1)

theorem roundMass_nonneg (x : ℝ) (z : ℤ) : 0 ≤ roundMass x z := by
  by_cases hz : z = ⌊x⌋
  · simp [roundMass, hz, (Int.fract_lt_one x).le]
  · by_cases hz' : z = ⌊x⌋ + 1
    · simp [roundMass, hz', Int.fract_nonneg x]
    · simp [roundMass, hz, hz']

theorem roundMass_eq_zero_of_notMem (x : ℝ) {z : ℤ}
    (hz : z ∉ lawBox (roundRadius x)) : roundMass x z = 0 := by
  have h1 : z ≠ ⌊x⌋ := by
    intro h
    subst z
    exact hz (floor_mem_roundBox x)
  have h2 : z ≠ ⌊x⌋ + 1 := by
    intro h
    subst z
    exact hz (floor_succ_mem_roundBox x)
  simp [roundMass, h1, h2]

theorem round_pair_subset (x : ℝ) :
    ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ) ⊆ lawBox (roundRadius x) := by
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact floor_mem_roundBox x
  · exact floor_succ_mem_roundBox x

/-- Evaluate any weighted sum against the adjacent-integer rounding law. -/
theorem sum_roundMass (x : ℝ) (f : ℤ → ℝ) :
    ∑ z ∈ lawBox (roundRadius x), roundMass x z * f z =
      (1 - Int.fract x) * f ⌊x⌋ + Int.fract x * f (⌊x⌋ + 1) := by
  have hne : ⌊x⌋ ≠ ⌊x⌋ + 1 := by omega
  calc
    (∑ z ∈ lawBox (roundRadius x), roundMass x z * f z) =
        ∑ z ∈ ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ), roundMass x z * f z := by
      symm
      apply Finset.sum_subset (round_pair_subset x)
      intro z hzbox hz
      have hz1 : z ≠ ⌊x⌋ := by simpa using fun h => hz (by simp [h])
      have hz2 : z ≠ ⌊x⌋ + 1 := by simpa using fun h => hz (by simp [h])
      simp [roundMass, hz1, hz2]
    _ = _ := by
      rw [Finset.sum_pair hne]
      simp [roundMass]

/-- The mean-preserving randomized rounding of a real number to its two
adjacent integers, packaged as a bounded probability law. -/
noncomputable def roundLaw (x : ℝ) : BoundedLaw where
  radius := roundRadius x
  mass := roundMass x
  mass_nonneg := roundMass_nonneg x
  mass_eq_zero := by
    intro z hz
    exact roundMass_eq_zero_of_notMem x (by simpa using hz)
  mass_sum := by
    change ∑ z ∈ lawBox (roundRadius x), roundMass x z = 1
    have h := sum_roundMass x (fun _ => 1)
    simpa using h

@[simp] theorem roundLaw_radius (x : ℝ) : (roundLaw x).radius = roundRadius x := rfl
@[simp] theorem roundLaw_mass (x : ℝ) : (roundLaw x).mass = roundMass x := rfl

theorem expect_roundLaw (x : ℝ) (f : ℤ → ℝ) :
    expect (roundLaw x) f =
      (1 - Int.fract x) * f ⌊x⌋ + Int.fract x * f (⌊x⌋ + 1) := by
  exact sum_roundMass x f

/-- Adjacent-integer rounding has mean exactly `x`. -/
theorem expect_roundLaw_id (x : ℝ) :
    expect (roundLaw x) (fun z => (z : ℝ)) = x := by
  rw [expect_roundLaw]
  have hx : Int.fract x + (⌊x⌋ : ℝ) = x := Int.fract_add_floor x
  push_cast
  nlinarith

/-- The exact second moment added by randomized rounding. -/
theorem expect_roundLaw_sq (x : ℝ) :
    expect (roundLaw x) (fun z => (z : ℝ) ^ 2) =
      x ^ 2 + Int.fract x * (1 - Int.fract x) := by
  rw [expect_roundLaw]
  have hx : Int.fract x + (⌊x⌋ : ℝ) = x := Int.fract_add_floor x
  have hx' : (⌊x⌋ : ℝ) = x - Int.fract x := by linarith
  push_cast
  rw [hx']
  ring

/-- The conditional variance of adjacent-integer rounding is
`fract x * (1-fract x)`. -/
theorem expect_roundLaw_centered_sq (x : ℝ) :
    expect (roundLaw x) (fun z => ((z : ℝ) - x) ^ 2) =
      Int.fract x * (1 - Int.fract x) := by
  rw [expect_roundLaw]
  have hx : Int.fract x + (⌊x⌋ : ℝ) = x := Int.fract_add_floor x
  push_cast
  nlinarith

theorem rounding_variance_le_quarter (x : ℝ) :
    Int.fract x * (1 - Int.fract x) ≤ 1 / 4 := by
  have h0 := Int.fract_nonneg x
  have h1 := (Int.fract_lt_one x).le
  nlinarith [sq_nonneg (Int.fract x - 1 / 2)]

/-- At an integer threshold, the positive-part function is affine on every
unit interval with integer endpoints, so randomized rounding preserves it. -/
theorem expect_roundLaw_posPart_sub (x : ℝ) (j : ℤ) :
    expect (roundLaw x) (fun z => max ((z : ℝ) - (j : ℝ)) 0) =
      max (x - (j : ℝ)) 0 := by
  rw [expect_roundLaw]
  by_cases hj : j ≤ ⌊x⌋
  · have hj0 : (j : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hj
    have hj1 : (j : ℝ) ≤ ((⌊x⌋ + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have hjx : (j : ℝ) ≤ x := hj0.trans (Int.floor_le x)
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ (⌊x⌋ : ℝ) - (j : ℝ)),
      max_eq_left (by linarith : (0 : ℝ) ≤ ((⌊x⌋ + 1 : ℤ) : ℝ) - (j : ℝ)),
      max_eq_left (by linarith : (0 : ℝ) ≤ x - (j : ℝ))]
    have hx : Int.fract x + (⌊x⌋ : ℝ) = x := Int.fract_add_floor x
    push_cast
    nlinarith
  · have hj : ⌊x⌋ + 1 ≤ j := by omega
    have hj0 : (⌊x⌋ : ℝ) ≤ (j : ℝ) := by
      have : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      push_cast at this
      linarith
    have hj1 : ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hjx : x ≤ (j : ℝ) := by
      have hx := Int.lt_floor_add_one x
      have hj1' : (⌊x⌋ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
      exact hx.le.trans hj1' 
    rw [max_eq_right (by linarith : (⌊x⌋ : ℝ) - (j : ℝ) ≤ 0),
      max_eq_right (by linarith : ((⌊x⌋ + 1 : ℤ) : ℝ) - (j : ℝ) ≤ 0),
      max_eq_right (by linarith : x - (j : ℝ) ≤ 0)]
    ring

/-- The first difference of positive parts is the integer tail indicator. -/
theorem posPart_firstDiff (z i : ℤ) :
    max ((z : ℝ) - (i : ℝ)) 0 - max ((z : ℝ) - ((i + 1 : ℤ) : ℝ)) 0 =
      tail z i := by
  by_cases h : i < z
  · have h0i : (i : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show i ≤ z by omega)
    have h1i : ((i + 1 : ℤ) : ℝ) ≤ (z : ℝ) := by
      exact_mod_cast (show i + 1 ≤ z by omega)
    have h0 : (0 : ℝ) ≤ (z : ℝ) - (i : ℝ) := sub_nonneg.mpr h0i
    have h1 : (0 : ℝ) ≤ (z : ℝ) - ((i + 1 : ℤ) : ℝ) := sub_nonneg.mpr h1i
    rw [max_eq_left h0, max_eq_left h1, tail, if_pos h]
    push_cast
    ring
  · have hz : z ≤ i := by omega
    have h0i : (z : ℝ) ≤ (i : ℝ) := by exact_mod_cast hz
    have h1i : (z : ℝ) ≤ ((i + 1 : ℤ) : ℝ) := by
      exact_mod_cast (show z ≤ i + 1 by omega)
    have h0 : (z : ℝ) - (i : ℝ) ≤ 0 := sub_nonpos.mpr h0i
    have h1 : (z : ℝ) - ((i + 1 : ℤ) : ℝ) ≤ 0 := sub_nonpos.mpr h1i
    rw [max_eq_right h0, max_eq_right h1, tail, if_neg h]
    ring

/-- A tail profile is the expectation of the first difference of positive
parts.  Consequently equal integer positive-part moments imply equal profiles. -/
theorem profile_eq_expect_posPart_firstDiff (L : BoundedLaw) (i : ℤ) :
    profile L i = expect L (fun z =>
      max ((z : ℝ) - (i : ℝ)) 0 - max ((z : ℝ) - ((i + 1 : ℤ) : ℝ)) 0) := by
  unfold profile expect
  apply Finset.sum_congr rfl
  intro z hz
  dsimp only
  rw [posPart_firstDiff]



theorem pairExpect_mul (L : BoundedLaw) (f g : ℤ → ℝ) :
    pairExpect L (fun z z' => f z * g z') = expect L f * expect L g := by
  unfold pairExpect expect
  calc
    (∑ z ∈ lawBox L.radius, ∑ z' ∈ lawBox L.radius,
        L.mass z * L.mass z' * (f z * g z')) =
        ∑ z ∈ lawBox L.radius, ∑ z' ∈ lawBox L.radius,
          (L.mass z * f z) * (L.mass z' * g z') := by
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro z' hz'
      ring
    _ = _ := (Finset.sum_mul_sum _ _ _ _).symm

theorem pairExpect_sub (L : BoundedLaw) (F G : ℤ → ℤ → ℝ) :
    pairExpect L (fun z z' => F z z' - G z z') =
      pairExpect L F - pairExpect L G := by
  unfold pairExpect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

/-- The second moment of the difference of two independent copies of a
symmetric integer random variable. -/
theorem pairExpect_sub_sq (L : BoundedLaw) (hsym : Symmetric L) :
    pairExpect L (fun z z' => ((z - z' : ℤ) : ℝ) ^ 2) =
      2 * expect L (fun z => (z : ℝ) ^ 2) := by
  have hmean := expect_id_eq_zero L hsym
  have htwo : expect L (fun z => 2 * (z : ℝ)) = 0 := by
    calc
      expect L (fun z => 2 * (z : ℝ)) = 2 * expect L (fun z => (z : ℝ)) := by
        unfold expect
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        ring
      _ = 0 := by rw [hmean]; ring
  have hfun : (fun (z z' : ℤ) => ((z - z' : ℤ) : ℝ) ^ 2) =
      (fun (z z' : ℤ) => (z : ℝ) ^ 2 * 1 + 1 * (z' : ℝ) ^ 2 -
        (2 * (z : ℝ)) * (z' : ℝ)) := by
    funext z z'
    push_cast
    ring
  rw [hfun, pairExpect_sub, pairExpect_add, pairExpect_mul, pairExpect_mul,
    pairExpect_mul, expect_const, htwo]
  ring


end LargestTypicalDegrees.RandomizedRounding
