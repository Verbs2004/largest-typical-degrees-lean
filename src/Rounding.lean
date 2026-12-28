import LargestTypicalDegrees

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- Lexicographic ranking key for threshold rounding: larger fractional parts
come first, and ties are broken in favour of the larger index. -/
noncomputable def roundingRankKey {ι : Type*} [LinearOrder ι] (P : ι → ℝ) (i : ι) :
    OrderDual ℝ ×ₗ OrderDual ι :=
  toLex (OrderDual.toDual (Int.fract (P i)), OrderDual.toDual i)

theorem roundingRankKey_injective {ι : Type*} [LinearOrder ι] (P : ι → ℝ) :
    Function.Injective (roundingRankKey P) := by
  intro i j h
  have hij := congrArg (fun z => (ofLex z).2) h
  change i = j at hij
  exact hij

/-- A rounding rule chooses which nonintegral values are rounded up. -/
noncomputable def roundedValue {ι : Type*} (P : ι → ℝ) (up : ι → Prop) [DecidablePred up] (i : ι) : ℤ :=
  if up i then ⌈P i⌉ else ⌊P i⌋

/-- The error made by a rounding rule. -/
noncomputable def roundingError {ι : Type*} (P : ι → ℝ) (up : ι → Prop) [DecidablePred up] (i : ι) : ℝ :=
  (roundedValue P up i : ℝ) - P i

/-- A common threshold controls all the errors of a rounding rule. -/
def ThresholdRule {ι : Type*} (P : ι → ℝ) (τ : ℝ) (up : ι → Prop) : Prop :=
  0 ≤ τ ∧ τ ≤ 1 ∧
    (∀ i, up i → τ ≤ Int.fract (P i) ∧ Int.fract (P i) ≠ 0) ∧
    (∀ i, ¬up i → Int.fract (P i) ≤ τ)

theorem roundingError_eq_one_sub_fract {ι : Type*} {P : ι → ℝ} {up : ι → Prop}
    [DecidablePred up] {i : ι} (hi : up i) (hne : Int.fract (P i) ≠ 0) :
    roundingError P up i = 1 - Int.fract (P i) := by
  rw [roundingError, roundedValue, if_pos hi]
  have hc : ⌈P i⌉ = ⌊P i⌋ + 1 :=
    (Int.ceil_eq_floor_add_one_iff_notMem (P i)).2 (Int.fract_ne_zero_iff.1 hne)
  rw [hc]
  push_cast
  linarith [Int.fract_add_floor (P i)]

theorem roundingError_eq_neg_fract {ι : Type*} {P : ι → ℝ} {up : ι → Prop}
    [DecidablePred up] {i : ι} (hi : ¬up i) :
    roundingError P up i = -Int.fract (P i) := by
  rw [roundingError, roundedValue, if_neg hi]
  linarith [Int.fract_add_floor (P i)]

/-- Equation (4.2) of the paper: all cumulative rounding errors lie in a
single interval of length one. -/
theorem roundingError_mem_of_threshold {ι : Type*} {P : ι → ℝ} {τ : ℝ}
    {up : ι → Prop} [DecidablePred up] (h : ThresholdRule P τ up) (i : ι) :
    roundingError P up i ∈ Set.Icc (-τ) (1 - τ) := by
  rcases h with ⟨hτ0, hτ1, hup, hdown⟩
  by_cases hi : up i
  · rcases hup i hi with ⟨hτi, hne⟩
    rw [roundingError_eq_one_sub_fract hi hne]
    constructor
    · have := (Int.fract_lt_one (P i)).le
      linarith
    · linarith
  · have hτi := hdown i hi
    rw [roundingError_eq_neg_fract hi]
    constructor
    · linarith
    · have := Int.fract_nonneg (P i)
      linarith

/-- Consequently every interval discrepancy formed from two cumulative
rounding errors has absolute value at most one. -/
theorem roundingError_sub_abs_le_one {ι : Type*} {P : ι → ℝ} {τ : ℝ}
    {up : ι → Prop} [DecidablePred up] (h : ThresholdRule P τ up) (a b : ι) :
    |roundingError P up b - roundingError P up a| ≤ 1 := by
  rcases roundingError_mem_of_threshold h a with ⟨ha0, ha1⟩
  rcases roundingError_mem_of_threshold h b with ⟨hb0, hb1⟩
  rw [abs_le]
  constructor <;> linarith

/-- Rounding up changes the floor by one exactly at nonintegral values. -/
theorem roundedValue_eq_floor_add {ι : Type*} {P : ι → ℝ} {up : ι → Prop}
    [DecidablePred up] (hup : ∀ i, up i → Int.fract (P i) ≠ 0) (i : ι) :
    roundedValue P up i = ⌊P i⌋ + if up i then 1 else 0 := by
  by_cases hi : up i
  · rw [roundedValue, if_pos hi, if_pos hi]
    exact (Int.ceil_eq_floor_add_one_iff_notMem (P i)).2
      (Int.fract_ne_zero_iff.1 (hup i hi))
  · rw [roundedValue, if_neg hi, if_neg hi]
    simp

/-- A rule with exactly `k` rounded-up values has sum exactly `k` above the
sum of all floors. -/
theorem sum_roundedValue {ι : Type*} [Fintype ι] (P : ι → ℝ) (up : ι → Prop)
    [DecidablePred up] (hup : ∀ i, up i → Int.fract (P i) ≠ 0) :
    (∑ i, roundedValue P up i) =
      (∑ i, ⌊P i⌋) + (Finset.univ.filter up).card := by
  calc
    (∑ i, roundedValue P up i) =
        ∑ i, (⌊P i⌋ + if up i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact roundedValue_eq_floor_add hup i
    _ = (∑ i, ⌊P i⌋) + ∑ i, (if up i then 1 else 0) := Finset.sum_add_distrib
    _ = (∑ i, ⌊P i⌋) + (Finset.univ.filter up).card := by
      rw [Finset.sum_boole]

/-- At an integer value, a threshold rule must round to that integer. -/
theorem roundedValue_eq_floor_of_fract_eq_zero {ι : Type*} {P : ι → ℝ} {τ : ℝ}
    {up : ι → Prop} [DecidablePred up] (h : ThresholdRule P τ up) {i : ι}
    (hi : Int.fract (P i) = 0) : roundedValue P up i = ⌊P i⌋ := by
  have hni : ¬up i := by
    intro hup
    exact h.2.2.1 i hup |>.2 hi
  simp [roundedValue, hni]

/-- The first differences of a threshold-rounded strictly interior profile are
binary. This is the discrete Maya-validity step in Lemma 4.2. -/
theorem roundedValue_firstDiff_mem_zero_one {P : ℤ → ℝ} {τ : ℝ} {up : ℤ → Prop}
    [DecidablePred up] (h : ThresholdRule P τ up)
    (hρ : ∀ j, 0 < P (j + 1) - P j ∧ P (j + 1) - P j < 1) (j : ℤ) :
    roundedValue P up (j + 1) - roundedValue P up j = 0 ∨
      roundedValue P up (j + 1) - roundedValue P up j = 1 := by
  let N : ℤ → ℤ := roundedValue P up
  let e : ℤ → ℝ := roundingError P up
  have he (i : ℤ) : (N i : ℝ) = P i + e i := by
    dsimp [N, e, roundingError]
    ring
  have hea := roundingError_mem_of_threshold h j
  have heb := roundingError_mem_of_threshold h (j + 1)
  have hd0 : -1 ≤ e (j + 1) - e j := by
    rcases hea with ⟨ha0, ha1⟩
    rcases heb with ⟨hb0, hb1⟩
    linarith
  have hd1 : e (j + 1) - e j ≤ 1 := by
    rcases hea with ⟨ha0, ha1⟩
    rcases heb with ⟨hb0, hb1⟩
    linarith
  have hdiff : ((N (j + 1) - N j : ℤ) : ℝ) =
      (P (j + 1) - P j) + (e (j + 1) - e j) := by
    push_cast
    rw [he, he]
    ring
  have hgt : (-1 : ℝ) < ((N (j + 1) - N j : ℤ) : ℝ) := by
    rw [hdiff]
    linarith [(hρ j).1]
  have hlt : ((N (j + 1) - N j : ℤ) : ℝ) < 2 := by
    rw [hdiff]
    linarith [(hρ j).2]
  have hgtZ : (-1 : ℤ) < N (j + 1) - N j := by exact_mod_cast hgt
  have hltZ : N (j + 1) - N j < (2 : ℤ) := by exact_mod_cast hlt
  change N (j + 1) - N j = 0 ∨ N (j + 1) - N j = 1
  omega

set_option linter.style.haveILetI false in
/-- **Finite threshold rounding.** If `k` is at most the number of
nonintegral entries, the `k` largest fractional parts (ties broken towards the
larger index) can be rounded up. The resulting rule has a common threshold and
exactly `k` rounded-up entries. -/
theorem exists_thresholdRule_card {ι : Type*} [Fintype ι] [LinearOrder ι]
    (P : ι → ℝ) {k : ℕ}
    (hk : k ≤ (Finset.univ.filter fun i => Int.fract (P i) ≠ 0).card) :
    ∃ (τ : ℝ) (up : ι → Prop), ThresholdRule P τ up ∧
      (@Finset.filter ι up (Classical.decPred up) Finset.univ).card = k := by
  classical
  let α := {i : ι // Int.fract (P i) ≠ 0}
  let m := Fintype.card α
  have hkm : k ≤ m := by
    simpa only [m, α, Fintype.card_subtype] using hk
  let key : α → OrderDual ℝ ×ₗ OrderDual ι := fun i => roundingRankKey P i.1
  have hkey : Function.Injective key := by
    intro i j hij
    apply Subtype.ext
    exact roundingRankKey_injective P hij
  let order : LinearOrder α := LinearOrder.lift' key hkey
  letI : LE α := order.toLE
  letI : LT α := order.toLT
  letI : LinearOrder α := order
  let e : Fin m ≃o α := Fintype.orderIsoFinOfCardEq α rfl
  let up : ι → Prop := fun i =>
    ∃ hi : Int.fract (P i) ≠ 0, (e.symm ⟨i, hi⟩).val < k
  letI : DecidablePred up := Classical.decPred up
  let τ : ℝ := if h : k < m then Int.fract (P (e ⟨k, h⟩).1) else 0
  have hcard_aux : Fintype.card {i : ι // up i} = k := by
    let eup : {i : ι // up i} ≃ Fin k :=
      { toFun := fun i => ⟨(e.symm ⟨i.1, i.2.1⟩).val, i.2.2⟩
        invFun := fun r =>
          let r' : Fin m := ⟨r.val, lt_of_lt_of_le r.isLt hkm⟩
          let a : α := e r'
          ⟨a.1, a.2, by
            have ha : (⟨a.1, a.2⟩ : α) = a := rfl
            rw [ha, e.symm_apply_apply]
            exact r.isLt⟩
        left_inv := by
          intro i
          apply Subtype.ext
          let r' : Fin m := ⟨(e.symm ⟨i.1, i.2.1⟩).val,
            lt_of_lt_of_le i.2.2 hkm⟩
          change (e r').1 = i.1
          have hr : r' = e.symm (⟨i.1, i.2.1⟩ : α) := by
            apply Fin.ext
            rfl
          rw [hr, e.apply_symm_apply]
        right_inv := by
          intro r
          apply Fin.ext
          let r' : Fin m := ⟨r.val, lt_of_lt_of_le r.isLt hkm⟩
          change (e.symm (e r')).val = r.val
          rw [e.symm_apply_apply] }
    calc
      Fintype.card {i : ι // up i} = Fintype.card (Fin k) := Fintype.card_congr eup
      _ = k := Fintype.card_fin k
  have hcard : (Finset.univ.filter up).card = k := by
    rw [← Fintype.card_subtype up]
    exact hcard_aux
  have hτ0 : 0 ≤ τ := by
    by_cases h : k < m
    · simp only [τ, dif_pos h]
      exact Int.fract_nonneg _
    · simp [τ, h]
  have hτ1 : τ ≤ 1 := by
    by_cases h : k < m
    · simp only [τ, dif_pos h]
      exact (Int.fract_lt_one _).le
    · simp [τ, h]
  have hup : ∀ i, up i → τ ≤ Int.fract (P i) ∧ Int.fract (P i) ≠ 0 := by
    intro i hi
    refine ⟨?_, hi.1⟩
    by_cases h : k < m
    · let r0 : Fin m := ⟨k, h⟩
      have hle : e.symm ⟨i, hi.1⟩ ≤ r0 := hi.2.le
      have horder : (⟨i, hi.1⟩ : α) ≤ e r0 := by
        simpa only [e.apply_symm_apply] using (e.le_iff_le.2 hle)
      change roundingRankKey P i ≤ roundingRankKey P (e r0).1 at horder
      rcases Prod.Lex.le_iff.1 horder with hlt | heq
      · have hfrac : Int.fract (P (e r0).1) < Int.fract (P i) :=
          OrderDual.toDual_lt_toDual.1 hlt
        simpa only [τ, dif_pos h, r0] using hfrac.le
      · have hfrac : Int.fract (P i) = Int.fract (P (e r0).1) := heq.1
        simpa only [τ, dif_pos h, r0] using hfrac.ge
    · simp [τ, h, Int.fract_nonneg]
  have hdown : ∀ i, ¬up i → Int.fract (P i) ≤ τ := by
    intro i hni
    by_cases hi0 : Int.fract (P i) = 0
    · simpa [hi0] using hτ0
    have hki : k ≤ (e.symm ⟨i, hi0⟩).val := by
      by_contra h
      exact hni ⟨hi0, Nat.lt_of_not_ge h⟩
    by_cases h : k < m
    · let r0 : Fin m := ⟨k, h⟩
      have hle : r0 ≤ e.symm ⟨i, hi0⟩ := hki
      have horder : e r0 ≤ (⟨i, hi0⟩ : α) := by
        simpa only [e.apply_symm_apply] using (e.le_iff_le.2 hle)
      change roundingRankKey P (e r0).1 ≤ roundingRankKey P i at horder
      rcases Prod.Lex.le_iff.1 horder with hlt | heq
      · have hfrac : Int.fract (P i) < Int.fract (P (e r0).1) :=
          OrderDual.toDual_lt_toDual.1 hlt
        simpa only [τ, dif_pos h, r0] using hfrac.le
      · have hfrac : Int.fract (P (e r0).1) = Int.fract (P i) := heq.1
        simpa only [τ, dif_pos h, r0] using hfrac.ge
    · have hmk : m ≤ k := Nat.le_of_not_gt h
      have hrk : (e.symm ⟨i, hi0⟩).val < k :=
        lt_of_lt_of_le (e.symm ⟨i, hi0⟩).isLt hmk
      exact False.elim (hni ⟨hi0, hrk⟩)
  exact ⟨τ, up, ⟨hτ0, hτ1, hup, hdown⟩, hcard⟩

/-- The threshold construction realizes any admissible exact integer total. -/
theorem exists_thresholdRule_sum_roundedValue {ι : Type*} [Fintype ι] [LinearOrder ι]
    (P : ι → ℝ) {k : ℕ}
    (hk : k ≤ (Finset.univ.filter fun i => Int.fract (P i) ≠ 0).card) :
    ∃ (τ : ℝ) (up : ι → Prop),
      ThresholdRule P τ up ∧
      (∑ i, @roundedValue ι P up (Classical.decPred up) i) =
        (∑ i, ⌊P i⌋) + k := by
  classical
  obtain ⟨τ, up, hτ, hcard⟩ := exists_thresholdRule_card P hk
  refine ⟨τ, up, hτ, ?_⟩
  rw [sum_roundedValue P up (fun i hi => (hτ.2.2.1 i hi).2), hcard]

/-- Each cumulative threshold-rounding error has absolute value at most one. -/
theorem abs_roundingError_le_one {ι : Type*} {P : ι → ℝ} {τ : ℝ}
    {up : ι → Prop} [DecidablePred up] (h : ThresholdRule P τ up) (i : ι) :
    |roundingError P up i| ≤ 1 := by
  rcases roundingError_mem_of_threshold h i with ⟨hi0, hi1⟩
  rw [abs_le]
  constructor
  · linarith [h.2.1]
  · linarith [h.1]

/-- The interval-discrepancy bound in Lemma 4.2, expressed directly in terms
of the rounded profile and its first differences. -/
theorem rounded_intervalDiscrepancy_abs_le_one {P : ℤ → ℝ} {τ : ℝ}
    {up : ℤ → Prop} [DecidablePred up] (h : ThresholdRule P τ up) (a b : ℤ) :
    |(((roundedValue P up b - roundedValue P up a : ℤ) : ℝ) -
      (P b - P a))| ≤ 1 := by
  have hr := roundingError_sub_abs_le_one h a b
  have heq : (((roundedValue P up b - roundedValue P up a : ℤ) : ℝ) -
      (P b - P a)) = roundingError P up b - roundingError P up a := by
    simp only [roundingError]
    push_cast
    ring
  rw [heq]
  exact hr

theorem ceil_eq_floor_add_of_fract_ne_zero {x : ℝ} (hx : Int.fract x ≠ 0) :
    ⌈x⌉ = ⌊x⌋ + 1 :=
  (Int.ceil_eq_floor_add_one_iff_notMem x).2 (Int.fract_ne_zero_iff.1 hx)

theorem ceil_eq_floor_of_fract_eq_zero {x : ℝ} (hx : Int.fract x = 0) :
    ⌈x⌉ = ⌊x⌋ := by
  have hp : (⌊x⌋ : ℝ) = x := by
    linarith [Int.fract_add_floor x]
  rw [← hp, Int.ceil_intCast, Int.floor_intCast]

/-- The sum of all ceilings exceeds the sum of all floors exactly by the
number of nonintegral entries. -/
theorem sum_ceil_eq_sum_floor_add_card {ι : Type*} [Fintype ι] (P : ι → ℝ) :
    (∑ i, ⌈P i⌉) = (∑ i, ⌊P i⌋) +
      (Finset.univ.filter fun i => Int.fract (P i) ≠ 0).card := by
  classical
  calc
    (∑ i, ⌈P i⌉) =
        ∑ i, (⌊P i⌋ + if Int.fract (P i) ≠ 0 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : Int.fract (P i) ≠ 0
      · rw [if_pos h, ceil_eq_floor_add_of_fract_ne_zero h]
      · rw [if_neg h, ceil_eq_floor_of_fract_eq_zero (not_not.mp h)]
        simp
    _ = (∑ i, ⌊P i⌋) + ∑ i, (if Int.fract (P i) ≠ 0 then 1 else 0) :=
      Finset.sum_add_distrib
    _ = (∑ i, ⌊P i⌋) +
        (Finset.univ.filter fun i => Int.fract (P i) ≠ 0).card := by
      rw [Finset.sum_boole]

/-- **Exact-total threshold rounding.** Every integer total between the
all-floor total and the all-ceiling total is attained by a common-threshold
rounding rule. -/
theorem exists_thresholdRule_sum_eq_target {ι : Type*} [Fintype ι] [LinearOrder ι]
    (P : ι → ℝ) (target : ℤ)
    (hfloor : (∑ i, ⌊P i⌋) ≤ target) (hceil : target ≤ (∑ i, ⌈P i⌉)) :
    ∃ (τ : ℝ) (up : ι → Prop),
      ThresholdRule P τ up ∧
      (∑ i, @roundedValue ι P up (Classical.decPred up) i) = target := by
  classical
  let k : ℕ := (target - (∑ i, ⌊P i⌋)).toNat
  have hk0 : 0 ≤ target - (∑ i, ⌊P i⌋) := sub_nonneg.2 hfloor
  have hkZ : (k : ℤ) = target - (∑ i, ⌊P i⌋) := Int.toNat_of_nonneg hk0
  have hk : k ≤ (Finset.univ.filter fun i => Int.fract (P i) ≠ 0).card := by
    have hceil' := hceil
    rw [sum_ceil_eq_sum_floor_add_card] at hceil'
    have hk' : (k : ℤ) ≤
        ((Finset.univ.filter fun i => Int.fract (P i) ≠ 0).card : ℤ) := by
      rw [hkZ]
      linarith
    exact_mod_cast hk'
  obtain ⟨τ, up, hτ, hsum⟩ := exists_thresholdRule_sum_roundedValue P hk
  refine ⟨τ, up, hτ, ?_⟩
  rw [hsum]
  exact eq_of_sub_eq_zero (by rw [hkZ]; ring)

/-- The exact-size form of the rounding construction. The hypotheses are the
floor and ceiling bounds on the reference area, with the same signs as in
Section 4.3 of the paper. -/
theorem exists_thresholdRule_area_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (P : ι → ℝ) (P0 : ι → ℤ) (n : ℤ)
    (hfloor : n ≤ ∑ i, (P0 i - ⌊P i⌋))
    (hceil : (∑ i, (P0 i - ⌈P i⌉)) ≤ n) :
    ∃ (τ : ℝ) (up : ι → Prop),
      ThresholdRule P τ up ∧
      (∑ i, (P0 i - @roundedValue ι P up (Classical.decPred up) i)) = n := by
  classical
  let target : ℤ := (∑ i, P0 i) - n
  have ht_floor : (∑ i, ⌊P i⌋) ≤ target := by
    dsimp [target]
    rw [Finset.sum_sub_distrib] at hfloor
    linarith
  have ht_ceil : target ≤ (∑ i, ⌈P i⌉) := by
    dsimp [target]
    rw [Finset.sum_sub_distrib] at hceil
    linarith
  obtain ⟨τ, up, hτ, hsum⟩ := exists_thresholdRule_sum_eq_target P target ht_floor ht_ceil
  refine ⟨τ, up, hτ, ?_⟩
  rw [Finset.sum_sub_distrib, hsum]
  dsimp [target]
  ring

end LargestTypicalDegrees
