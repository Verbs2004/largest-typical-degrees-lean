import GlobalMaximalEstimates
import LogCosineWeightL1

/-!
# Variation and support bounds for the discrete `H^(1/2)` energy

Short-lag variation and long-lag support give an explicit energy estimate.  A
shifted telescoping majorant controls the inverse-square tail.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- The explicit integer translation equivalence used for reindexing. -/
def intShiftEquiv (r : ℤ) : ℤ ≃ ℤ where
  toFun := fun i => i + r
  invFun := fun i => i - r
  left_inv := by intro i; ring
  right_inv := by intro i; ring

@[simp] theorem intShiftEquiv_apply (r i : ℤ) : intShiftEquiv r i = i + r := rfl

/-- A finite set containing the support of every length-`r` difference. -/
def shiftSupport (s : Finset ℤ) (r : ℤ) : Finset ℤ :=
  s ∪ s.image (fun j => j - r)

theorem hasFiniteSupport_shift_sub (s : Finset ℤ) (b : ℤ → ℝ)
    (hb : ∀ j ∉ s, b j = 0) (r : ℤ) :
    Function.HasFiniteSupport (fun i => b (i + r) - b i) := by
  apply Set.Finite.subset (shiftSupport s r).finite_toSet
  intro i hi
  by_cases h : i ∈ shiftSupport s r
  · exact h
  · exfalso
    apply hi
    have hi1 : i ∉ s := by
      intro his
      exact h (Finset.mem_union_left _ his)
    have hi2 : i + r ∉ s := by
      intro his
      apply h
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i + r, his, by omega⟩
    change b (i + r) - b i = 0
    rw [hb i hi1, hb (i + r) hi2, sub_self]

theorem hasFiniteSupport_abs_shift_sub (s : Finset ℤ) (b : ℤ → ℝ)
    (hb : ∀ j ∉ s, b j = 0) (r : ℤ) :
    Function.HasFiniteSupport (fun i => |b (i + r) - b i|) := by
  apply Set.Finite.subset (hasFiniteSupport_shift_sub s b hb r)
  intro i hi
  by_cases h : i ∈ Function.support (fun i => b (i + r) - b i)
  · exact h
  · exfalso
    apply hi
    simp only [Function.mem_support, ne_eq, not_not] at h
    change |b (i + r) - b i| = 0
    simp [h]

theorem hasFiniteSupport_sq_shift_sub (s : Finset ℤ) (b : ℤ → ℝ)
    (hb : ∀ j ∉ s, b j = 0) (r : ℤ) :
    Function.HasFiniteSupport (fun i => (b (i + r) - b i) ^ 2) := by
  apply Set.Finite.subset (hasFiniteSupport_shift_sub s b hb r)
  intro i hi
  by_cases h : i ∈ Function.support (fun i => b (i + r) - b i)
  · exact h
  · exfalso
    apply hi
    simp only [Function.mem_support, ne_eq, not_not] at h
    change (b (i + r) - b i) ^ 2 = 0
    simp [h]

/-- Translation preserves finite support. -/
theorem hasFiniteSupport_comp_addRight {f : ℤ → ℝ}
    (hf : Function.HasFiniteSupport f) (r : ℤ) :
    Function.HasFiniteSupport (fun i => f (i + r)) := by
  have H : ((fun i : ℤ => i + r) ⁻¹' Function.support f).Finite :=
    hf.preimage (fun a ha b hb heq => by omega)
  apply Set.Finite.subset H
  intro i hi
  exact hi

theorem summable_abs_shift_sub (s : Finset ℤ) (b : ℤ → ℝ)
    (hb : ∀ j ∉ s, b j = 0) (r : ℤ) :
    Summable (fun i => |b (i + r) - b i|) :=
  summable_of_hasFiniteSupport (hasFiniteSupport_abs_shift_sub s b hb r)

/-- Total variation of an integer sequence. -/
noncomputable def totalVariation (b : ℤ → ℝ) : ℝ :=
  ∑' i : ℤ, |b (i + 1) - b i|

theorem totalVariation_nonneg (b : ℤ → ℝ) : 0 ≤ totalVariation b :=
  tsum_nonneg (fun i => abs_nonneg _)

/-- The shifted first-difference sum is the total variation. -/
theorem tsum_abs_step_eq_totalVariation (s : Finset ℤ) (b : ℤ → ℝ)
    (hb : ∀ j ∉ s, b j = 0) (r : ℤ) :
    (∑' i : ℤ, |b (i + r + 1) - b (i + r)|) = totalVariation b := by
  let e := intShiftEquiv r
  have H := e.tsum_eq (fun i : ℤ => |b (i + 1) - b i|)
  exact H

/-- Triangle inequality in `ℓ¹` for one further shift. -/
theorem tsum_abs_shift_add_le (s : Finset ℤ) (b : ℤ → ℝ)
    (hb : ∀ j ∉ s, b j = 0) (r : ℤ) :
    (∑' i : ℤ, |b (i + r + 1) - b i|) ≤
      totalVariation b + ∑' i : ℤ, |b (i + r) - b i| := by
  let A : ℤ → ℝ := fun i => |b (i + r + 1) - b i|
  let B : ℤ → ℝ := fun i => |b (i + r + 1) - b (i + r)|
  let C : ℤ → ℝ := fun i => |b (i + r) - b i|
  have hA : Summable A := by
    apply summable_of_hasFiniteSupport
    simpa only [A, add_assoc] using hasFiniteSupport_abs_shift_sub s b hb (r + 1)
  have hB : Summable B := by
    apply summable_of_hasFiniteSupport
    exact hasFiniteSupport_comp_addRight (hasFiniteSupport_abs_shift_sub s b hb 1) r
  have hC : Summable C := summable_abs_shift_sub s b hb r
  have hpoint (i : ℤ) : A i ≤ B i + C i := by
    dsimp [A, B, C]
    calc
      |b (i + r + 1) - b i| = |(b (i + r + 1) - b (i + r)) + (b (i + r) - b i)| := by
        congr 1 <;> ring
      _ ≤ _ := abs_add_le _ _
  calc
    (∑' i : ℤ, A i) ≤ ∑' i : ℤ, (B i + C i) :=
      Summable.tsum_le_tsum hpoint hA (hB.add hC)
    _ = (∑' i : ℤ, B i) + ∑' i : ℤ, C i := hB.tsum_add hC
    _ = totalVariation b + ∑' i : ℤ, C i := by
      rw [tsum_abs_step_eq_totalVariation s b hb r]

/-- **Total variation bounds the `ℓ¹` mass of every shift.** -/
theorem tsum_abs_shift_le_mul_totalVariation (s : Finset ℤ) (b : ℤ → ℝ)
    (hb : ∀ j ∉ s, b j = 0) (r : ℕ) :
    (∑' i : ℤ, |b (i + (r : ℤ)) - b i|) ≤ (r : ℝ) * totalVariation b := by
  induction r with
  | zero => simp
  | succ r ih =>
      have H := tsum_abs_shift_add_le s b hb (r : ℤ)
      have hV := totalVariation_nonneg b
      calc
        (∑' i : ℤ, |b (i + ((r + 1 : ℕ) : ℤ)) - b i|) =
            ∑' i : ℤ, |b (i + (r : ℤ) + 1) - b i| := by
          apply tsum_congr
          intro i
          congr 2 <;> push_cast <;> ring
        _ ≤ totalVariation b + ∑' i : ℤ, |b (i + (r : ℤ)) - b i| := H
        _ ≤ totalVariation b + (r : ℝ) * totalVariation b := by linarith [ih]
        _ = ((r + 1 : ℕ) : ℝ) * totalVariation b := by push_cast; ring

/-- Long shifts have at most twice the `ℓ¹` mass of the sequence. -/
theorem tsum_abs_shift_le_two_l1 (s : Finset ℤ) (b : ℤ → ℝ)
    (hb : ∀ j ∉ s, b j = 0) (r : ℤ) :
    (∑' i : ℤ, |b (i + r) - b i|) ≤ 2 * ∑' i : ℤ, |b i| := by
  let A : ℤ → ℝ := fun i => |b (i + r) - b i|
  let B : ℤ → ℝ := fun i => |b (i + r)| + |b i|
  have hA : Summable A := summable_abs_shift_sub s b hb r
  have habsSupport : Function.HasFiniteSupport (fun i => |b i|) := by
    apply Set.Finite.subset s.finite_toSet
    intro i hi
    by_cases h : i ∈ s
    · exact h
    · exfalso
      apply hi
      simp [hb i h]
  have habs : Summable (fun i => |b i|) := summable_of_hasFiniteSupport habsSupport
  have hshift : Summable (fun i => |b (i + r)|) :=
    summable_of_hasFiniteSupport (hasFiniteSupport_comp_addRight habsSupport r)
  have hB : Summable B := hshift.add habs
  have hpoint (i : ℤ) : A i ≤ B i := by
    dsimp [A, B]
    exact abs_sub _ _
  calc
    (∑' i : ℤ, A i) ≤ ∑' i : ℤ, B i := Summable.tsum_le_tsum hpoint hA hB
    _ = (∑' i : ℤ, |b (i + r)|) + ∑' i : ℤ, |b i| := hshift.tsum_add habs
    _ = 2 * ∑' i : ℤ, |b i| := by
      have H : (∑' i : ℤ, |b (i + r)|) = ∑' i : ℤ, |b i| := by
        simpa only [intShiftEquiv_apply, Function.comp_def] using
          (intShiftEquiv r).tsum_eq (fun i : ℤ => |b i|)
      rw [H]
      ring

/-- Squared shifts are bounded by `2M` times their absolute values. -/
theorem tsum_shift_sq_le_two_mul_abs (s : Finset ℤ) (b : ℤ → ℝ)
    (hb : ∀ j ∉ s, b j = 0) {M : ℝ} (hM : 0 ≤ M) (hbM : ∀ i, |b i| ≤ M)
    (r : ℤ) :
    (∑' i : ℤ, (b (i + r) - b i) ^ 2) ≤ 2 * M * ∑' i : ℤ, |b (i + r) - b i| := by
  have hsq : Summable (fun i => (b (i + r) - b i) ^ 2) :=
    summable_of_hasFiniteSupport (hasFiniteSupport_sq_shift_sub s b hb r)
  have habs := summable_abs_shift_sub s b hb r
  have hpoint (i : ℤ) : (b (i + r) - b i) ^ 2 ≤ 2 * M * |b (i + r) - b i| := by
    have hbi : |b (i + r) - b i| ≤ 2 * M := by
      calc
        |b (i + r) - b i| ≤ |b (i + r)| + |b i| := abs_sub _ _
        _ ≤ 2 * M := by linarith [hbM i, hbM (i + r)]
    have hnon := abs_nonneg (b (i + r) - b i)
    calc
      (b (i + r) - b i) ^ 2 = |b (i + r) - b i| * |b (i + r) - b i| := by rw [← sq_abs, pow_two]
      _ ≤ (2 * M) * |b (i + r) - b i| := mul_le_mul_of_nonneg_right hbi hnon
  calc
    (∑' i : ℤ, (b (i + r) - b i) ^ 2) ≤
        ∑' i : ℤ, (2 * M) * |b (i + r) - b i| :=
      Summable.tsum_le_tsum hpoint hsq (habs.mul_left (2 * M))
    _ = 2 * M * ∑' i : ℤ, |b (i + r) - b i| := by rw [tsum_mul_left]

/-- Shifted telescoping majorant for the inverse-square tail past `R`. -/
noncomputable def tailMajorant (R r : ℕ) : ℝ :=
  if r = 0 then 0 else
    4 * (1 / ((R : ℝ) + (r : ℝ) - 1) - 1 / ((R : ℝ) + (r : ℝ)))

theorem tailMajorant_nonneg {R : ℕ} (hR : 1 ≤ R) (r : ℕ) : 0 ≤ tailMajorant R r := by
  by_cases hr : r = 0
  · simp [tailMajorant, hr]
  · have hrR : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hrR' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have hp : 0 < (R : ℝ) + (r : ℝ) - 1 := by linarith
    have hle : (R : ℝ) + (r : ℝ) - 1 ≤ (R : ℝ) + (r : ℝ) := by linarith
    have hi : 1 / ((R : ℝ) + (r : ℝ)) ≤ 1 / ((R : ℝ) + (r : ℝ) - 1) := by
      exact one_div_le_one_div_of_le hp hle
    simp only [tailMajorant, hr, if_false]
    linarith

/-- The base sequence of the telescoping majorant. -/
noncomputable def tailBase (R r : ℕ) : ℝ :=
  if r = 0 then 1 / (R : ℝ) else 1 / ((R : ℝ) + (r : ℝ) - 1)

theorem tailMajorant_eq_sub {R : ℕ} (hR : 1 ≤ R) (r : ℕ) :
    tailMajorant R r = 4 * (tailBase R r - tailBase R (r + 1)) := by
  cases r with
  | zero =>
      have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
      simp [tailMajorant, tailBase]
  | succ r =>
      simp only [tailMajorant, tailBase, Nat.cast_add, Nat.cast_one, Nat.succ_ne_zero,
        if_false]
      ring

/-- Finite-range evaluation of the shifted telescoping majorant. -/
theorem sum_range_tailMajorant {R : ℕ} (hR : 1 ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    (∑ r ∈ range n, tailMajorant R r) =
      4 * (1 / (R : ℝ) - 1 / ((R : ℝ) + (n : ℝ) - 1)) := by
  rw [show (∑ r ∈ range n, tailMajorant R r) =
      ∑ r ∈ range n, 4 * (tailBase R r - tailBase R (r + 1)) by
    apply sum_congr rfl
    intro r hr
    exact tailMajorant_eq_sub hR r]
  rw [← Finset.mul_sum, Finset.sum_range_sub']
  simp [tailBase, (show n ≠ 0 by omega)]

/-- The shifted telescoping series has sum `4/R`. -/
theorem hasSum_tailMajorant {R : ℕ} (hR : 1 ≤ R) :
    HasSum (tailMajorant R) (4 / (R : ℝ)) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (tailMajorant_nonneg hR) _).2
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + (R : ℝ) - 1)) atTop (𝓝 0) := by
    have H := (tendsto_add_atTop_iff_nat (R - 1)).2
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    convert H using 1
    funext n
    push_cast [hR]
    ring
  have hlim := ((tendsto_const_nhds (x := (1 / (R : ℝ)))).sub ht).const_mul 4
  have hlim' : Tendsto (fun x : ℕ => 4 * (1 / (R : ℝ) - 1 / ((x : ℝ) + (R : ℝ) - 1)))
      atTop (𝓝 (4 / (R : ℝ))) := by
    convert hlim using 1 <;> ring
  apply hlim'.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [sum_range_tailMajorant hR hn]
  push_cast
  ring

/-- Pointwise comparison of the inverse-square tail with the telescoping majorant. -/
theorem tail_inv_sq_le_majorant {R : ℕ} (hR : 1 ≤ R) (r : ℕ) :
    (if R < r then 1 / (r : ℝ) ^ 2 else 0) ≤ tailMajorant R r := by
  by_cases hr : R < r
  · rw [if_pos hr]
    have hr0 : r ≠ 0 := by omega
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hRr : (R : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hgap : (1 : ℝ) ≤ (r : ℝ) - (R : ℝ) := by
      have hg : 1 ≤ r - R := by omega
      have hgR : (1 : ℝ) ≤ ((r - R : ℕ) : ℝ) := by exact_mod_cast hg
      rw [Nat.cast_sub (by omega : R ≤ r)] at hgR
      linarith
    have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
    have hpos1 : 0 < (R : ℝ) + (r : ℝ) - 1 := by linarith
    have hpos2 : 0 < (R : ℝ) + (r : ℝ) := by positivity
    let q : ℝ := ((R : ℝ) + (r : ℝ) - 1) * ((R : ℝ) + (r : ℝ))
    have hq : 0 < q := mul_pos hpos1 hpos2
    have hg : tailMajorant R r = 4 / q := by
      simp only [tailMajorant, hr0, if_false]
      dsimp [q]
      field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
      ring
    rw [hg, div_le_div_iff₀ (sq_pos_of_pos hrpos) hq]
    have hle1 : (R : ℝ) + (r : ℝ) ≤ 2 * (r : ℝ) := by linarith
    have hle2 : (R : ℝ) + (r : ℝ) - 1 ≤ 2 * (r : ℝ) := by linarith
    have hp := mul_le_mul hle2 hle1 (by positivity) (by positivity)
    nlinarith
  · rw [if_neg hr]
    exact tailMajorant_nonneg hR r

/-- The inverse-square tail past `R` is at most `4/R`. -/
theorem tsum_tail_inv_sq_le {R : ℕ} (hR : 1 ≤ R) :
    (∑' r : ℕ, if R < r then 1 / (r : ℝ) ^ 2 else 0) ≤ 4 / (R : ℝ) := by
  have hg := (hasSum_tailMajorant hR).summable
  have htail : Summable (fun r : ℕ => if R < r then 1 / (r : ℝ) ^ 2 else 0) := by
    apply Summable.of_nonneg_of_le (f := tailMajorant R)
    · intro r
      split_ifs <;> positivity
    · exact tail_inv_sq_le_majorant hR
    · exact hg
  exact (Summable.tsum_le_tsum (tail_inv_sq_le_majorant hR) htail hg).trans_eq
    (hasSum_tailMajorant hR).tsum_eq

/-- **Variation/support bound for the discrete `H^(1/2)` energy.** -/
theorem hHalfEnergy_le_variation_support (s : Finset ℤ) (b : ℤ → ℝ)
    (hb : ∀ j ∉ s, b j = 0) {M : ℝ} (hM : 0 ≤ M) (hbM : ∀ i, |b i| ≤ M)
    {R : ℕ} (hR : 1 ≤ R) :
    hHalfEnergy b ≤
      4 * M * totalVariation b * (1 + Real.log ((R + 1 : ℕ) : ℝ)) +
        16 * M * (∑' i : ℤ, |b i|) / (R : ℝ) := by
  let V : ℝ := totalVariation b
  let L : ℝ := ∑' i : ℤ, |b i|
  let q0 : ℕ → ℝ := fun r => if r ≤ R then 4 * M * V / ((r : ℝ) + 1) else 0
  let q1 : ℕ → ℝ := fun r => 4 * M * L * tailMajorant R r
  let q : ℕ → ℝ := fun r => q0 r + q1 r
  have hV : 0 ≤ V := totalVariation_nonneg b
  have hL : 0 ≤ L := tsum_nonneg (fun i => abs_nonneg _)
  have hML : 0 ≤ 4 * M * L := by positivity
  have hq0 : Summable q0 := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (range (R + 1)).finite_toSet
    intro r hr
    by_cases hmem : r ∈ range (R + 1)
    · exact hmem
    · exfalso
      apply hr
      simp only [q0]
      rw [if_neg (by simp only [mem_range, not_lt] at hmem; omega)]
  have hq1 : Summable q1 := (hasSum_tailMajorant hR).summable.mul_left (4 * M * L)
  have hq : Summable q := hq0.add hq1
  have ha := summable_hHalfEnergy_terms s b hb
  have hpoint (r : ℕ) : 1 / (r : ℝ) ^ 2 * ∑' i : ℤ, (b (i + (r : ℤ)) - b i) ^ 2 ≤ q r := by
    by_cases hr : r ≤ R
    · have hsq := tsum_shift_sq_le_two_mul_abs s b hb hM hbM (r : ℤ)
      have habs := tsum_abs_shift_le_mul_totalVariation s b hb r
      have hs : (∑' i : ℤ, (b (i + (r : ℤ)) - b i) ^ 2) ≤
          2 * M * ((r : ℝ) * V) := by
        exact hsq.trans (mul_le_mul_of_nonneg_left habs (by positivity))
      have hq1nonneg : 0 ≤ q1 r := by
        exact mul_nonneg hML (tailMajorant_nonneg hR r)
      calc
        1 / (r : ℝ) ^ 2 * ∑' i : ℤ, (b (i + (r : ℤ)) - b i) ^ 2 ≤
            1 / (r : ℝ) ^ 2 * (2 * M * ((r : ℝ) * V)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 2 * M * V / (r : ℝ) := by
          by_cases hr0 : r = 0
          · subst r
            simp
          · have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
            field_simp [ne_of_gt hrpos]
        _ ≤ 4 * M * V / ((r : ℝ) + 1) := by
          by_cases hr0 : r = 0
          · subst r
            have h4 : 0 ≤ 4 * M * V := by positivity
            simpa using h4
          · have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
            rw [div_le_div_iff₀ hrpos (by positivity)]
            have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
            have hMV : 0 ≤ M * V := mul_nonneg hM hV
            nlinarith
        _ ≤ q0 r + q1 r := by
          have hq0eq : q0 r = 4 * M * V / ((r : ℝ) + 1) := by simp [q0, hr]
          rw [← hq0eq]
          exact le_add_of_nonneg_right hq1nonneg
        _ = q r := rfl
    · have hsq := tsum_shift_sq_le_two_mul_abs s b hb hM hbM (r : ℤ)
      have habs := tsum_abs_shift_le_two_l1 s b hb (r : ℤ)
      have hmul : 2 * M * (∑' i : ℤ, |b (i + (r : ℤ)) - b i|) ≤
          2 * M * (2 * L) := mul_le_mul_of_nonneg_left habs (by positivity)
      have hs : (∑' i : ℤ, (b (i + (r : ℤ)) - b i) ^ 2) ≤ 4 * M * L := by
        calc
          _ ≤ 2 * M * (2 * L) := hsq.trans hmul
          _ = 4 * M * L := by ring
      have htail := tail_inv_sq_le_majorant hR r
      have hq0zero : q0 r = 0 := by simp [q0, hr]
      calc
        1 / (r : ℝ) ^ 2 * ∑' i : ℤ, (b (i + (r : ℤ)) - b i) ^ 2 ≤
            1 / (r : ℝ) ^ 2 * (4 * M * L) := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = (4 * M * L) * (if R < r then 1 / (r : ℝ) ^ 2 else 0) := by
          rw [if_pos (by omega : R < r)]
          ring
        _ ≤ (4 * M * L) * tailMajorant R r :=
          mul_le_mul_of_nonneg_left htail hML
        _ = q0 r + q1 r := by rw [hq0zero, zero_add]
        _ = q r := rfl
  have hmain : hHalfEnergy b ≤ ∑' r : ℕ, q r := by
    unfold hHalfEnergy
    exact Summable.tsum_le_tsum hpoint ha hq
  have hq0sum : (∑' r : ℕ, q0 r) =
      4 * M * V * ∑ r ∈ range (R + 1), 1 / ((r : ℝ) + 1) := by
    rw [tsum_eq_sum (s := range (R + 1))]
    · rw [Finset.mul_sum]
      apply sum_congr rfl
      intro r hr
      simp [q0, Nat.lt_succ_iff.mp (mem_range.mp hr), div_eq_mul_inv]
    · intro r hr
      simp only [q0]
      rw [if_neg (by simp only [mem_range, not_lt] at hr; omega)]
  have hharm : (∑ r ∈ range (R + 1), 1 / ((r : ℝ) + 1)) ≤
      1 + Real.log ((R + 1 : ℕ) : ℝ) := by
    have H := harmonic_le_one_add_log (R + 1)
    rw [PoissonMean.harmonic_cast_eq_sum_range] at H
    convert H using 1
    · apply sum_congr rfl
      intro r hr
      norm_cast
  have hq0bound : (∑' r : ℕ, q0 r) ≤
      4 * M * V * (1 + Real.log ((R + 1 : ℕ) : ℝ)) := by
    rw [hq0sum]
    exact mul_le_mul_of_nonneg_left hharm (by positivity)
  have hq1sum : (∑' r : ℕ, q1 r) = 16 * M * L / (R : ℝ) := by
    dsimp [q1]
    rw [tsum_mul_left, (hasSum_tailMajorant hR).tsum_eq]
    ring
  calc
    hHalfEnergy b ≤ ∑' r : ℕ, q r := hmain
    _ = (∑' r : ℕ, q0 r) + ∑' r : ℕ, q1 r := hq0.tsum_add hq1
    _ ≤ (4 * M * V * (1 + Real.log ((R + 1 : ℕ) : ℝ))) +
        16 * M * L / (R : ℝ) := add_le_add hq0bound hq1sum.le
    _ = _ := by dsimp [V, L]

end LargestTypicalDegrees
