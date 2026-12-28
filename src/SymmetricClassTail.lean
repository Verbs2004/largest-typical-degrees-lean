import SymmetricClasses
import FactorialBounds

/-!
# Quadratic tail of inverse symmetric-group conjugacy-class sizes
-/

namespace LargestTypicalDegrees

open scoped BigOperators Nat Classical
open Finset

/-- Per-class inverse-size bound at a fixed support. -/
theorem permClassCard_inv_le {n s : ℕ} (hs : 0 < s) (hsn : s ≤ n)
    (C : ConjClasses (Sym n)) (hC : classSupport C = s) :
    (RealCharacterTable.classCard C)⁻¹ ≤
      (2 : ℝ) ^ s * (Real.sqrt s) ^ s * (Real.exp 1 / n) ^ s := by
  subst s
  let τ := classCycleType C
  let z : ℝ := nonfixedCentralizer τ
  have hτ : ∀ a ∈ τ, 2 ≤ a := by
    intro a ha
    exact classCycleType_two_le ha
  have hz0 : 0 ≤ z := by
    dsimp [z, nonfixedCentralizer]
    positivity
  have hz : z ≤ (2 : ℝ) ^ (classSupport C) * (Real.sqrt (classSupport C)) ^ (classSupport C) := by
    have h₁ : z ≤ (2 ^ (classSupport C) * (classSupport C / 2) ^ (classSupport C / 2) : ℕ) := by
      dsimp [z, τ]
      exact_mod_cast cycleCentralizer_le (classCycleType C) hτ
    have h₂ : ((classSupport C / 2 : ℕ) : ℝ) ^ (classSupport C / 2) ≤
        (Real.sqrt (classSupport C)) ^ (classSupport C) := by
      calc
        ((classSupport C / 2 : ℕ) : ℝ) ^ (classSupport C / 2) ≤
            (classSupport C : ℝ) ^ (classSupport C / 2) := by
          apply pow_le_pow_left₀ (Nat.cast_nonneg _)
          · exact_mod_cast Nat.div_le_self (classSupport C) 2
        _ ≤ _ := pow_half_le_sqrt_pow (by exact_mod_cast hs) _
    calc
      z ≤ ((2 ^ (classSupport C) * (classSupport C / 2) ^ (classSupport C / 2) : ℕ) : ℝ) := h₁
      _ = (2 : ℝ) ^ (classSupport C) *
          ((classSupport C / 2 : ℕ) : ℝ) ^ (classSupport C / 2) := by
        simp [Nat.cast_mul, Nat.cast_pow]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left h₂
        positivity
  have hdesc := pow_div_exp_le_descFactorial hs hsn
  have hn : 0 < n := hs.trans_le hsn
  have hden : (0 : ℝ) < ((n : ℝ) / Real.exp 1) ^ (classSupport C) := by
    apply pow_pos
    exact div_pos (by exact_mod_cast hn) (Real.exp_pos _)
  rw [permClassCard_inv]
  change z / (n.descFactorial (classSupport C) : ℝ) ≤ _
  calc
    z / (n.descFactorial (classSupport C) : ℝ) ≤
        z / ((n : ℝ) / Real.exp 1) ^ (classSupport C) := by
      gcongr
    _ = z * (Real.exp 1 / n) ^ (classSupport C) := by
      simp only [div_eq_mul_inv, ← inv_pow, mul_inv_rev, inv_inv]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right hz
      positivity

/-- The inverse-class-size sum over one support fiber. -/
theorem sum_supportFiber_inv_le {n s : ℕ} [Fintype (ConjClasses (Sym n))]
    (hs : 0 < s) (hsn : s ≤ n) :
    (∑ C ∈ supportFiber n s, (RealCharacterTable.classCard C)⁻¹) ≤
      (4 * Real.exp 1 * Real.sqrt s / n) ^ s := by
  have hn : 0 < n := hs.trans_le hsn
  calc
    _ ≤ ∑ _C ∈ supportFiber n s,
        (2 : ℝ) ^ s * (Real.sqrt s) ^ s * (Real.exp 1 / n) ^ s := by
      apply Finset.sum_le_sum
      intro C hC
      exact permClassCard_inv_le hs hsn C (Finset.mem_filter.mp hC).2
    _ = ((supportFiber n s).card : ℝ) *
        ((2 : ℝ) ^ s * (Real.sqrt s) ^ s * (Real.exp 1 / n) ^ s) := by
      simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ s * ((2 : ℝ) ^ s * (Real.sqrt s) ^ s *
        (Real.exp 1 / n) ^ s) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_supportFiber_le n s
    _ = (4 * Real.exp 1 * Real.sqrt s / n) ^ s := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num]
      simp only [mul_pow, div_pow]
      ring

/-- A finite geometric tail with ratio at most one half. -/
theorem sum_Icc_four_pow_le {q : ℝ} (hq : 0 ≤ q) (hqhalf : q ≤ 1 / 2) (n : ℕ) :
    (∑ s ∈ Finset.Icc 4 n, q ^ s) ≤ 2 * q ^ 4 := by
  by_cases hn : 4 ≤ n
  · have hterm (s : ℕ) (hs : s ∈ Finset.Icc 4 n) : q ^ s ≤ q ^ 4 * (1 / 2) ^ (s - 4) := by
      have hs4 : 4 ≤ s := (Finset.mem_Icc.mp hs).1
      calc
        q ^ s = q ^ 4 * q ^ (s - 4) := by
          rw [← pow_add]
          congr
          omega
        _ ≤ q ^ 4 * (1 / 2) ^ (s - 4) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq 4)
          exact pow_le_pow_left₀ hq hqhalf _
    have hgeom : (∑ s ∈ Finset.Icc 4 n, (1 / (2 : ℝ)) ^ (s - 4)) ≤ 2 := by
      have heq : (∑ s ∈ Finset.Icc 4 n, (1 / (2 : ℝ)) ^ (s - 4)) =
          ∑ k ∈ range (n - 3), (1 / (2 : ℝ)) ^ k := by
        apply Finset.sum_bij (fun s _ => s - 4)
        · intro s hs
          apply Finset.mem_range.mpr
          have hs' := Finset.mem_Icc.mp hs
          omega
        · intro a ha b hb hab
          have ha' := Finset.mem_Icc.mp ha
          have hb' := Finset.mem_Icc.mp hb
          omega
        · intro k hk
          refine ⟨k + 4, ?_, ?_⟩
          · apply Finset.mem_Icc.mpr
            have hk' := Finset.mem_range.mp hk
            omega
          · rfl
        · intro s hs
          rfl
      rw [heq]
      exact sum_geometric_two_le _
    calc
      _ ≤ ∑ s ∈ Finset.Icc 4 n, q ^ 4 * (1 / 2) ^ (s - 4) := by
        exact Finset.sum_le_sum hterm
      _ = q ^ 4 * ∑ s ∈ Finset.Icc 4 n, (1 / 2) ^ (s - 4) := by
        rw [Finset.mul_sum]
      _ ≤ q ^ 4 * 2 := mul_le_mul_of_nonneg_left hgeom (pow_nonneg hq 4)
      _ = 2 * q ^ 4 := by ring
  · have hempty : Finset.Icc 4 n = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simp [hempty, pow_nonneg hq]

/-- Inverse sizes over nonidentity classes, with the finite-set instances exposed
in the type of the definition. -/
noncomputable def nonidentityInvSum (n : ℕ) [Fintype (ConjClasses (Sym n))]
    [DecidableEq (ConjClasses (Sym n))] : ℝ :=
  ∑ C ∈ Finset.univ.erase (1 : ConjClasses (Sym n)),
    (RealCharacterTable.classCard C)⁻¹

/-- Reindex nonidentity conjugacy classes by their support. -/
theorem nonidentity_class_sum_eq (n : ℕ) [Fintype (ConjClasses (Sym n))]
    [DecidableEq (ConjClasses (Sym n))] :
    nonidentityInvSum n =
    ∑ s ∈ Finset.Icc 2 n, ∑ C ∈ supportFiber n s,
      (RealCharacterTable.classCard C)⁻¹ := by
  unfold nonidentityInvSum
  have hfiber (s : ℕ) (hs : 2 ≤ s) :
      ((Finset.univ.erase (1 : ConjClasses (Sym n))).filter fun C => classSupport C = s) =
        supportFiber n s := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, supportFiber]
    constructor
    · rintro ⟨hne, h⟩
      exact h
    · intro h
      refine ⟨⟨?_, trivial⟩, h⟩
      intro heq
      have hz := classSupport_eq_zero_iff C
      have := hz.mpr heq
      omega
  have hmaps : ∀ C ∈ Finset.univ.erase (1 : ConjClasses (Sym n)),
      classSupport C ∈ Finset.Icc 2 n := by
    intro C hC
    have hne : C ≠ 1 := (Finset.mem_erase.mp hC).1
    exact Finset.mem_Icc.mpr ⟨two_le_classSupport_of_ne_one hne, classSupport_le C⟩
  have hsum := Finset.sum_fiberwise_of_maps_to hmaps
    (fun C : ConjClasses (Sym n) => (RealCharacterTable.classCard C)⁻¹)
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [hfiber s (Finset.mem_Icc.mp hs).1]

/-- Explicit quadratic bound for the nonidentity inverse-class-size sum.
The threshold ensures `4e / √n ≤ 1/2`. -/
theorem nonidentity_class_sum_le {n : ℕ} [Fintype (ConjClasses (Sym n))]
    [DecidableEq (ConjClasses (Sym n))]
    (hn4 : 4 ≤ n) (hn : 64 * Real.exp 1 ^ 2 ≤ (n : ℝ)) :
    nonidentityInvSum n ≤
      (4 * Real.exp 1 * Real.sqrt 2 / n) ^ 2 +
      (4 * Real.exp 1 * Real.sqrt 3 / n) ^ 3 +
      2 * (4 * Real.exp 1 / Real.sqrt n) ^ 4 := by
  let q : ℝ := 4 * Real.exp 1 / Real.sqrt n
  have hnpos : (0 : ℝ) < n := by
    have he : 0 < 64 * Real.exp 1 ^ 2 := by positivity
    linarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqhalf : q ≤ 1 / 2 := by
    have hs : 8 * Real.exp 1 ≤ Real.sqrt n := by
      apply (Real.le_sqrt (by positivity) (by positivity)).2
      nlinarith [Real.exp_pos (1 : ℝ)]
    dsimp [q]
    apply (div_le_iff₀ (Real.sqrt_pos_of_pos hnpos)).2
    nlinarith [Real.exp_pos (1 : ℝ)]
  rw [nonidentity_class_sum_eq]
  have hsplit : Finset.Icc 2 n = {2, 3} ∪ Finset.Icc 4 n := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hsplit, Finset.sum_union]
  · have htwo := sum_supportFiber_inv_le (n := n) (s := 2) (by decide) (by omega)
    have hthree := sum_supportFiber_inv_le (n := n) (s := 3) (by decide) (by omega)
    have htail : (∑ s ∈ Finset.Icc 4 n, ∑ C ∈ supportFiber n s,
        (RealCharacterTable.classCard C)⁻¹) ≤
        ∑ s ∈ Finset.Icc 4 n, q ^ s := by
      apply Finset.sum_le_sum
      intro s hs
      have hs' := Finset.mem_Icc.mp hs
      calc
        _ ≤ (4 * Real.exp 1 * Real.sqrt s / n) ^ s :=
          sum_supportFiber_inv_le (by omega) hs'.2
        _ ≤ q ^ s := by
          apply pow_le_pow_left₀ (by positivity)
          calc
            4 * Real.exp 1 * Real.sqrt s / n ≤
                4 * Real.exp 1 * Real.sqrt n / n := by
              apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact Real.sqrt_le_sqrt (by exact_mod_cast hs'.2)
            _ = q := by
              dsimp [q]
              field_simp [ne_of_gt hnpos, Real.sqrt_ne_zero'.mpr hnpos]
              exact Real.sq_sqrt hnpos.le
    have htail2 := htail.trans (sum_Icc_four_pow_le hq hqhalf n)
    rw [Finset.sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
    dsimp [q] at htail2
    nlinarith
  · apply Finset.disjoint_left.mpr
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hs ⊢
    omega

/-- Explicit constant in the quadratic inverse-class-size bound. -/
noncomputable def classTailConstant : ℝ :=
  32 * Real.exp 1 ^ 2 + 192 * Real.sqrt 3 * Real.exp 1 ^ 3 +
    512 * Real.exp 1 ^ 4

/-- The nonidentity inverse-class-size sum is at most an explicit constant times
`n⁻²`. -/
theorem nonidentity_class_sum_le_quadratic {n : ℕ} [Fintype (ConjClasses (Sym n))]
    [DecidableEq (ConjClasses (Sym n))]
    (hn4 : 4 ≤ n) (hn : 64 * Real.exp 1 ^ 2 ≤ (n : ℝ)) :
    nonidentityInvSum n ≤ classTailConstant / (n : ℝ) ^ 2 := by
  have hmain := nonidentity_class_sum_le hn4 hn
  have hnpos : (0 : ℝ) < n := by
    have he : 0 < 64 * Real.exp 1 ^ 2 := by positivity
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h2 : (4 * Real.exp 1 * Real.sqrt 2 / (n : ℝ)) ^ 2 =
      32 * Real.exp 1 ^ 2 / (n : ℝ) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    (field_simp [ne_of_gt hnpos]; ring)
  have h3 : (4 * Real.exp 1 * Real.sqrt 3 / (n : ℝ)) ^ 3 =
      192 * Real.sqrt 3 * Real.exp 1 ^ 3 / (n : ℝ) ^ 3 := by
    have hs3 : (Real.sqrt (3 : ℝ)) ^ 3 = 3 * Real.sqrt 3 := by
      calc
        (Real.sqrt (3 : ℝ)) ^ 3 = (Real.sqrt 3) ^ 2 * Real.sqrt 3 := by ring
        _ = 3 * Real.sqrt 3 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [div_pow, mul_pow, mul_pow, hs3]
    (field_simp [ne_of_gt hnpos]; ring)
  have h4 : 2 * (4 * Real.exp 1 / Real.sqrt n) ^ 4 =
      512 * Real.exp 1 ^ 4 / (n : ℝ) ^ 2 := by
    have hs : (Real.sqrt (n : ℝ)) ^ 4 = (n : ℝ) ^ 2 := by
      calc
        (Real.sqrt (n : ℝ)) ^ 4 = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
        _ = (n : ℝ) ^ 2 := by rw [Real.sq_sqrt hnpos.le]
    rw [div_pow, mul_pow, hs]
    (field_simp [ne_of_gt hnpos]; ring)
  rw [h2, h3, h4] at hmain
  have hinv : (1 : ℝ) / (n : ℝ) ^ 3 ≤ 1 / (n : ℝ) ^ 2 := by
    apply (div_le_div_iff₀ (pow_pos hnpos 3) (pow_pos hnpos 2)).2
    have hp : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      exact pow_le_pow_right₀ hn1 (by decide)
    nlinarith
  have hthird : 192 * Real.sqrt 3 * Real.exp 1 ^ 3 / (n : ℝ) ^ 3 ≤
      192 * Real.sqrt 3 * Real.exp 1 ^ 3 / (n : ℝ) ^ 2 := by
    have hc : 0 ≤ 192 * Real.sqrt 3 * Real.exp 1 ^ 3 := by positivity
    calc
      _ = (192 * Real.sqrt 3 * Real.exp 1 ^ 3) * (1 / (n : ℝ) ^ 3) := by ring
      _ ≤ (192 * Real.sqrt 3 * Real.exp 1 ^ 3) * (1 / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hinv hc
      _ = _ := by ring
  unfold classTailConstant
  calc
    _ ≤ 32 * Real.exp 1 ^ 2 / (n : ℝ) ^ 2 +
        192 * Real.sqrt 3 * Real.exp 1 ^ 3 / (n : ℝ) ^ 3 +
        512 * Real.exp 1 ^ 4 / (n : ℝ) ^ 2 := hmain
    _ ≤ 32 * Real.exp 1 ^ 2 / (n : ℝ) ^ 2 +
        192 * Real.sqrt 3 * Real.exp 1 ^ 3 / (n : ℝ) ^ 2 +
        512 * Real.exp 1 ^ 4 / (n : ℝ) ^ 2 := by linarith
    _ = classTailConstant / (n : ℝ) ^ 2 := by
      unfold classTailConstant
      ring

end LargestTypicalDegrees
