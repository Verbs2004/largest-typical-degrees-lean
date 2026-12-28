import Rounding

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- Under the rounding partition's unit interval-discrepancy bound, the
integer offset from the floor has only three possible values. -/
theorem floor_offset_mem_of_abs_sub_le_one {N : ℤ} {m : ℝ}
    (h : |(N : ℝ) - m| ≤ 1) :
    N - ⌊m⌋ = -1 ∨ N - ⌊m⌋ = 0 ∨ N - ⌊m⌋ = 1 := by
  have hb := abs_le.1 h
  let k : ℤ := N - ⌊m⌋
  have hm : (N : ℝ) - m = (k : ℝ) - Int.fract m := by
    dsimp [k]
    push_cast
    linarith [Int.fract_add_floor m]
  have hk0 : -1 ≤ k := by
    by_contra hn
    have hk : k ≤ -2 := by omega
    have hkR : (k : ℝ) ≤ (-2 : ℤ) := by exact_mod_cast hk
    have hf := Int.fract_nonneg m
    norm_num at hkR
    linarith [hb.1]
  have hk1 : k ≤ 1 := by
    by_contra hn
    have hk : 2 ≤ k := by omega
    have hkR : (2 : ℤ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hf := Int.fract_lt_one m
    norm_num at hkR
    linarith [hb.2]
  change k = -1 ∨ k = 0 ∨ k = 1
  omega

/-- Step 1 of the maximal-degree proof: the integer residual is either zero
or two whenever the discrepancy is at most one. -/
theorem roundingResidual_eq_zero_or_two_of_abs_sub_le_one {N : ℤ} {m : ℝ}
    (h : |(N : ℝ) - m| ≤ 1) : roundingResidual N m = 0 ∨ roundingResidual N m = 2 := by
  rcases floor_offset_mem_of_abs_sub_le_one h with hk | hk | hk
  · right
    have hN : N = ⌊m⌋ - 1 := by omega
    norm_num [roundingResidual, hN]
  · left
    have hN : N = ⌊m⌋ := by omega
    simp [roundingResidual, hN]
  · left
    have hN : N = ⌊m⌋ + 1 := by omega
    simp [roundingResidual, hN]

/-- The only nonzero residual under the unit discrepancy bound is the
integer-`m`, left-neighbour exceptional case from the paper. -/
theorem roundingResidual_eq_two_iff_of_abs_sub_le_one {N : ℤ} {m : ℝ}
    (h : |(N : ℝ) - m| ≤ 1) :
    roundingResidual N m = 2 ↔ N = ⌊m⌋ - 1 ∧ m = (⌊m⌋ : ℝ) := by
  constructor
  · intro hr
    have hb := abs_le.1 h
    rcases floor_offset_mem_of_abs_sub_le_one h with hk | hk | hk
    · have hN : N = ⌊m⌋ - 1 := by omega
      refine ⟨hN, ?_⟩
      have hm : (N : ℝ) - m = (-1 : ℝ) - Int.fract m := by
        rw [hN]
        push_cast
        linarith [Int.fract_add_floor m]
      have hf := Int.fract_nonneg m
      have hfz : Int.fract m = 0 := by linarith [hb.1]
      linarith [Int.fract_add_floor m]
    · exfalso
      have hN : N = ⌊m⌋ := by omega
      simp [roundingResidual, hN] at hr
    · exfalso
      have hN : N = ⌊m⌋ + 1 := by omega
      simp [roundingResidual, hN] at hr
  · rintro ⟨hN, hm⟩
    rw [roundingResidual, hN]
    push_cast
    ring

/-- In particular the exceptional residual is at most two. -/
theorem roundingResidual_le_two_of_abs_sub_le_one {N : ℤ} {m : ℝ}
    (h : |(N : ℝ) - m| ≤ 1) : roundingResidual N m ≤ 2 := by
  rcases roundingResidual_eq_zero_or_two_of_abs_sub_le_one h with hr | hr
  · norm_num [hr]
  · norm_num [hr]

/-- The fractional-part quadratic is nonnegative. -/
theorem roundingQ_nonneg (m : ℝ) : 0 ≤ roundingQ m := by
  exact mul_nonneg (Int.fract_nonneg m) (sub_nonneg.2 (Int.fract_lt_one m).le)

/-- Two elementary bounds which control the quadratic at adjacent integers. -/
theorem roundingQ_le_fract (m : ℝ) : roundingQ m ≤ Int.fract m := by
  rw [roundingQ]
  nlinarith [sq_nonneg (Int.fract m)]

theorem roundingQ_le_one_sub_fract (m : ℝ) : roundingQ m ≤ 1 - Int.fract m := by
  rw [roundingQ]
  nlinarith [sq_nonneg (1 - Int.fract m)]

/-- On one floor interval, the exact quadratic difference formula. -/
theorem roundingQ_sub (m n : ℝ) :
    roundingQ n - roundingQ m =
      (Int.fract n - Int.fract m) * (1 - Int.fract m - Int.fract n) := by
  simp only [roundingQ]
  ring

/-- The sawtooth quadratic is globally 1-Lipschitz, including across integer
boundaries. -/
theorem roundingQ_lipschitz_aux (m n : ℝ) (hmn : m ≤ n) :
    |roundingQ m - roundingQ n| ≤ |m - n| := by
  rw [abs_sub_comm (roundingQ m), abs_of_nonpos (sub_nonpos.2 hmn), neg_sub]
  by_cases hfloor : ⌊m⌋ = ⌊n⌋
  · have hnm : n - m = Int.fract n - Int.fract m := by
      simp only [Int.fract]
      rw [← hfloor]
      ring
    have hd : 0 ≤ Int.fract n - Int.fract m := by linarith
    have hfactor : |1 - Int.fract m - Int.fract n| ≤ 1 := by
      rw [abs_le]
      constructor
      · linarith [(Int.fract_lt_one m), (Int.fract_lt_one n)]
      · linarith [Int.fract_nonneg m, Int.fract_nonneg n]
    rw [roundingQ_sub, abs_mul, abs_of_nonneg hd]
    calc
      (Int.fract n - Int.fract m) * |1 - Int.fract m - Int.fract n| ≤
          (Int.fract n - Int.fract m) * 1 :=
        mul_le_mul_of_nonneg_left hfactor hd
      _ = n - m := by linarith
  · have hfl : ⌊m⌋ < ⌊n⌋ := lt_of_le_of_ne (Int.floor_le_floor hmn) hfloor
    have hflZ : (1 : ℤ) ≤ ⌊n⌋ - ⌊m⌋ := by omega
    have hflR : (1 : ℝ) ≤ (⌊n⌋ : ℝ) - (⌊m⌋ : ℝ) := by exact_mod_cast hflZ
    have hnm : n - m = (Int.fract n - Int.fract m) +
        ((⌊n⌋ : ℝ) - (⌊m⌋ : ℝ)) := by
      simp only [Int.fract]
      ring
    calc
      |roundingQ n - roundingQ m| ≤ |roundingQ n| + |roundingQ m| := abs_sub _ _
      _ = roundingQ n + roundingQ m := by
        rw [abs_of_nonneg (roundingQ_nonneg n), abs_of_nonneg (roundingQ_nonneg m)]
      _ ≤ Int.fract n + (1 - Int.fract m) :=
        add_le_add (roundingQ_le_fract n) (roundingQ_le_one_sub_fract m)
      _ ≤ n - m := by linarith

theorem roundingQ_lipschitz (m n : ℝ) : |roundingQ m - roundingQ n| ≤ |m - n| := by
  rcases le_total m n with hmn | hnm
  · exact roundingQ_lipschitz_aux m n hmn
  · rw [abs_sub_comm (roundingQ m), abs_sub_comm m n]
    exact roundingQ_lipschitz_aux n m hnm

/-- A nonzero residual under the unit bound occurs exactly at an integer
profile value, with the integer particle count one step to its left. -/
theorem integer_and_eq_left_of_roundingResidual_ne_zero {N : ℤ} {m : ℝ}
    (h : |(N : ℝ) - m| ≤ 1) (hr : roundingResidual N m ≠ 0) :
    m = (⌊m⌋ : ℝ) ∧ N = ⌊m⌋ - 1 := by
  have hr2 : roundingResidual N m = 2 :=
    (roundingResidual_eq_zero_or_two_of_abs_sub_le_one h).resolve_left hr
  have hp := (roundingResidual_eq_two_iff_of_abs_sub_le_one h).1 hr2
  exact ⟨hp.2, hp.1⟩

/-- The residual sum is bounded by twice the number of exceptional sites. -/
theorem sum_roundingResidual_le_two_mul_card {ι : Type*} [Fintype ι]
    (N : ι → ℤ) (m : ι → ℝ)
    (h : ∀ a, |(N a : ℝ) - m a| ≤ 1) :
    (∑ a, roundingResidual (N a) (m a)) ≤
      2 * (Finset.univ.filter fun a => roundingResidual (N a) (m a) ≠ 0).card := by
  classical
  rw [← Finset.sum_filter_ne_zero Finset.univ]
  calc
    (∑ a ∈ Finset.univ with roundingResidual (N a) (m a) ≠ 0,
        roundingResidual (N a) (m a)) ≤
        (Finset.univ.filter fun a => roundingResidual (N a) (m a) ≠ 0).card • (2 : ℝ) := by
      apply Finset.sum_le_card_nsmul
      intro a ha
      exact roundingResidual_le_two_of_abs_sub_le_one (h a)
    _ = 2 * (Finset.univ.filter fun a => roundingResidual (N a) (m a) ≠ 0).card := by
      rw [nsmul_eq_mul]
      ring

/-- The exceptional sites are among the sites where `m` is integral, giving
the residual estimate used in Step 1 of the rounding-partition energy proof. -/
theorem sum_roundingResidual_le_two_mul_integerHits {ι : Type*} [Fintype ι]
    (N : ι → ℤ) (m : ι → ℝ)
    (h : ∀ a, |(N a : ℝ) - m a| ≤ 1) :
    (∑ a, roundingResidual (N a) (m a)) ≤
      2 * (Finset.univ.filter fun a => m a = (⌊m a⌋ : ℝ)).card := by
  classical
  calc
    (∑ a, roundingResidual (N a) (m a)) ≤
        2 * (Finset.univ.filter fun a => roundingResidual (N a) (m a) ≠ 0).card :=
      sum_roundingResidual_le_two_mul_card N m h
    _ ≤ 2 * (Finset.univ.filter fun a => m a = (⌊m a⌋ : ℝ)).card := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      exact_mod_cast Finset.card_le_card (show
        (Finset.univ.filter fun a => roundingResidual (N a) (m a) ≠ 0) ⊆
          (Finset.univ.filter fun a => m a = (⌊m a⌋ : ℝ)) by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact (integer_and_eq_left_of_roundingResidual_ne_zero (h a) ha).1)

/-- Finite weighted form of equation (4.3), with arbitrary nonnegative lag
weights allowed. -/
theorem sum_weighted_integer_discrepancy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : κ → ℝ) (N : κ → ι → ℤ) (m : κ → ι → ℝ) :
    (∑ h, c h * ∑ a, ((N h a : ℝ) - m h a) ^ 2) =
      ∑ h, c h * ∑ a, (roundingQ (m h a) +
        roundingS (m h a) * ((N h a : ℝ) - m h a) + roundingResidual (N h a) (m h a)) := by
  apply Finset.sum_congr rfl
  intro h hh
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  exact integer_discrepancy (N h a) (m h a)

/-- Dropping all nonnegative integer residuals in the weighted discrepancy
identity gives the finite Sturmian lower bound. -/
theorem sum_weighted_sturmian_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : κ → ℝ) (hc : ∀ h, 0 ≤ c h) (N : κ → ι → ℤ) (m : κ → ι → ℝ) :
    (∑ h, c h * ∑ a, (roundingQ (m h a) +
        roundingS (m h a) * ((N h a : ℝ) - m h a))) ≤
      ∑ h, c h * ∑ a, ((N h a : ℝ) - m h a) ^ 2 := by
  apply Finset.sum_le_sum
  intro h hh
  apply mul_le_mul_of_nonneg_left _ (hc h)
  apply Finset.sum_le_sum
  intro a ha
  exact rounding_lower_bound (N h a) (m h a)

end LargestTypicalDegrees
