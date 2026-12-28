import ArcsineWeightedReference
import VariationEnergy

/-!
# The actual arcsine linear-discrepancy coefficient

This module specializes the sawtooth coefficient from Lemma 4.3 to the
accepted smoothed arcsine window means.  It proves the logarithmic height,
global variation, and cutoff support estimates used by the accepted
variation/support `H^(1/2)` theorem.  It does not identify this coefficient
with a covering or with a generic count PMF.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- Integer-site window sums. -/
noncomputable def windowSumInt (h : ℕ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑ r ∈ Finset.range h, v (i + (r : ℤ))

/-- The actual coefficient `b_i` in the linear discrepancy term, before the
fixed-interval cutoff. -/
noncomputable def arcsineLinearCoefficient (t : ℝ) (J : ℕ) (i : ℤ) : ℝ :=
  ∑ h ∈ Finset.Icc 2 J, hookCoeff h *
    windowSumInt h (fun a => roundingS (arcsineWindowMean t h a))
      (i - (h : ℤ) + 1)

/-- The coefficient restricted to the fixed interval `[L,R]`, exactly as in
the paper's support cutoff. -/
noncomputable def arcsineLinearCoefficientCutoff (t : ℝ) (J : ℕ) (L R : ℤ) (i : ℤ) : ℝ :=
  if i ∈ Finset.Icc L R then arcsineLinearCoefficient t J i else 0

/-- The sawtooth coefficient is bounded by one. -/
theorem abs_roundingS_le_one (m : ℝ) : |roundingS m| ≤ 1 := by
  rw [abs_le]
  have h0 := Int.fract_nonneg m
  have h1 := Int.fract_lt_one m
  constructor <;> dsimp [roundingS] <;> linarith

/-- A length-`h` window of the sawtooth coefficient has absolute value at
most `h`. -/
theorem abs_windowSumInt_roundingS_le (m : ℤ → ℝ) (h : ℕ) (i : ℤ) :
    |windowSumInt h (fun a => roundingS (m a)) i| ≤ (h : ℝ) := by
  calc
    |windowSumInt h (fun a => roundingS (m a)) i| ≤
        ∑ r ∈ Finset.range h, |roundingS (m (i + (r : ℤ)))| := by
      unfold windowSumInt
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.range h, (1 : ℝ) := by
      exact Finset.sum_le_sum fun _ _ => abs_roundingS_le_one _
    _ = (h : ℝ) := by simp

/-- Sum of `1/h` through `J` is the real harmonic number. -/
theorem sum_Icc_inv_eq_harmonic (J : ℕ) :
    (∑ h ∈ Finset.Icc 1 J, 1 / (h : ℝ)) = (harmonic J : ℝ) := by
  rw [Concentration.harmonic_real_eq_sum_Icc]
  apply Finset.sum_congr rfl
  intro h _
  simp [one_div]

/-- **Logarithmic height of the actual arcsine coefficient.** -/
theorem abs_arcsineLinearCoefficient_le {t : ℝ} (ht : 0 < t) {J : ℕ} (hJ : 1 ≤ J) (i : ℤ) :
    |arcsineLinearCoefficient t J i| ≤ 2 * (1 + Real.log (J : ℝ)) := by
  have hmain : |arcsineLinearCoefficient t J i| ≤
      ∑ h ∈ Finset.Icc 2 J, (2 : ℝ) / (h : ℝ) := by
    calc
      |arcsineLinearCoefficient t J i| ≤
          ∑ h ∈ Finset.Icc 2 J, |hookCoeff h *
            windowSumInt h (fun a => roundingS (arcsineWindowMean t h a))
              (i - (h : ℤ) + 1)| := by
        unfold arcsineLinearCoefficient
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ Finset.Icc 2 J, (2 : ℝ) / (h : ℝ) := by
        apply Finset.sum_le_sum
        intro h hh
        have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh).1
        have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
        have hhpos : (0 : ℝ) < (h : ℝ) := by linarith
        rw [abs_mul, abs_of_nonneg (hookCoeff_nonneg_all h)]
        calc
          hookCoeff h * |windowSumInt h (fun a => roundingS (arcsineWindowMean t h a))
              (i - (h : ℤ) + 1)| ≤ hookCoeff h * (h : ℝ) :=
            mul_le_mul_of_nonneg_left (abs_windowSumInt_roundingS_le _ _ _)
              (hookCoeff_nonneg_all h)
          _ ≤ (2 / (h : ℝ) ^ 2) * (h : ℝ) :=
            mul_le_mul_of_nonneg_right (hookCoeff_le_two_div_sq h) hhpos.le
          _ = 2 / (h : ℝ) := by field_simp
  calc
    |arcsineLinearCoefficient t J i| ≤ ∑ h ∈ Finset.Icc 2 J, (2 : ℝ) / (h : ℝ) := hmain
    _ = 2 * ∑ h ∈ Finset.Icc 2 J, 1 / (h : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ ≤ 2 * ∑ h ∈ Finset.Icc 1 J, 1 / (h : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro h hh
        simp only [Finset.mem_Icc] at hh ⊢
        omega
      · intro h _ _
        positivity
    _ = 2 * (harmonic J : ℝ) := by rw [sum_Icc_inv_eq_harmonic]
    _ ≤ 2 * (1 + Real.log (J : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log J) (by norm_num)

/-- The cutoff coefficient has the same logarithmic height bound. -/
theorem abs_arcsineLinearCoefficientCutoff_le {t : ℝ} (ht : 0 < t)
    {J : ℕ} (hJ : 1 ≤ J) (L R i : ℤ) :
    |arcsineLinearCoefficientCutoff t J L R i| ≤ 2 * (1 + Real.log (J : ℝ)) := by
  unfold arcsineLinearCoefficientCutoff
  split_ifs with hi
  · exact abs_arcsineLinearCoefficient_le ht hJ i
  · have hlog : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg (by exact_mod_cast hJ)
    norm_num
    linarith

/-- Finite-range variation of the actual coefficient, after an arbitrary
integer translation. -/
theorem sum_range_abs_arcsineLinearCoefficient_step_le
    {t : ℝ} (ht : 0 < t) (J : ℕ) (L : ℤ) (n : ℕ) :
    (∑ r ∈ Finset.range n,
      |arcsineLinearCoefficient t J (L + ((r + 1 : ℕ) : ℤ)) -
        arcsineLinearCoefficient t J (L + (r : ℤ))|) ≤ 8 * (J : ℝ) := by
  let m : ℕ → ℕ → ℝ := fun h r =>
    arcsineWindowMean t h (L + (r : ℤ) - (h : ℤ) + 1)
  have hm : ∀ h, Antitone (m h) := by
    intro h a b hab
    exact antitone_arcsineWindowMean ht h (by omega)
  have hm0 : ∀ h, m h 0 ≤ (h : ℝ) := fun h => arcsineWindowMean_le _ _ _
  have hmnonneg : ∀ h a, 0 ≤ m h a := fun h a => arcsineWindowMean_nonneg _ _ _
  have H := sum_range_abs_weightedWindowSum_roundingS_le_eight_mul
    m hm hm0 hmnonneg n J
  have hnext (r h : ℕ) :
      windowSum h (fun a => roundingS (m h a)) (r + 1) =
        windowSumInt h (fun a => roundingS (arcsineWindowMean t h a))
          (L + ((r + 1 : ℕ) : ℤ) - (h : ℤ) + 1) := by
    unfold windowSum windowSumInt
    apply Finset.sum_congr rfl
    intro s hs
    apply congrArg (fun z : ℤ => roundingS (arcsineWindowMean t h z))
    dsimp [m]
    push_cast
    ring
  have hcurr (r h : ℕ) :
      windowSum h (fun a => roundingS (m h a)) r =
        windowSumInt h (fun a => roundingS (arcsineWindowMean t h a))
          (L + (r : ℤ) - (h : ℤ) + 1) := by
    unfold windowSum windowSumInt
    apply Finset.sum_congr rfl
    intro s hs
    apply congrArg (fun z : ℤ => roundingS (arcsineWindowMean t h z))
    dsimp [m]
    push_cast
    ring
  simp_rw [hnext, hcurr] at H
  simpa only [arcsineLinearCoefficient] using H

/-- Outside a sufficiently large symmetric box, consecutive values of the
uncut arcsine coefficient are equal. -/
theorem arcsineLinearCoefficient_step_eq_zero_of_notMem_box
    {t : ℝ} (ht : 0 < t) (J n : ℕ)
    (hn : ⌈2 * t⌉ + (J : ℤ) + 1 ≤ (n : ℤ)) {i : ℤ}
    (hi : i ∉ Finset.Ico (-(n : ℤ)) (n : ℤ)) :
    arcsineLinearCoefficient t J (i + 1) - arcsineLinearCoefficient t J i = 0 := by
  simp only [Finset.mem_Ico, not_and_or, not_le] at hi
  rcases hi with hi | hi
  · have hwin (h : ℕ) (hh : h ∈ Finset.Icc 2 J) (k : ℤ) (hk : k = 0 ∨ k = 1) :
        windowSumInt h (fun a => roundingS (arcsineWindowMean t h a))
          (i + k - (h : ℤ) + 1) = (h : ℝ) := by
      unfold windowSumInt
      calc
        _ = ∑ _r ∈ Finset.range h, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro r hr
          have hm : arcsineWindowMean t h (i + k - (h : ℤ) + 1 + (r : ℤ)) =
              (h : ℝ) := by
            apply arcsineWindowMean_eq_of_add_le_neg_support ht
            have hr' : r < h := Finset.mem_range.mp hr
            have hhJ : h ≤ J := (Finset.mem_Icc.mp hh).2
            rcases hk with rfl | rfl <;> push_cast <;> omega
          change roundingS (arcsineWindowMean t h
            (i + k - (h : ℤ) + 1 + (r : ℤ))) = 1
          rw [hm]
          simp [roundingS]
        _ = (h : ℝ) := by simp
    apply sub_eq_zero.mpr
    unfold arcsineLinearCoefficient
    apply Finset.sum_congr rfl
    intro h hh
    rw [hwin h hh 1 (Or.inr rfl),
      show windowSumInt h (fun a => roundingS (arcsineWindowMean t h a))
        (i - (h : ℤ) + 1) = (h : ℝ) from by
          simpa using hwin h hh 0 (Or.inl rfl)]
  · have hwin (h : ℕ) (hh : h ∈ Finset.Icc 2 J) (k : ℤ) (hk : k = 0 ∨ k = 1) :
        windowSumInt h (fun a => roundingS (arcsineWindowMean t h a))
          (i + k - (h : ℤ) + 1) = (h : ℝ) := by
      unfold windowSumInt
      calc
        _ = ∑ _r ∈ Finset.range h, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro r hr
          have hm : arcsineWindowMean t h (i + k - (h : ℤ) + 1 + (r : ℤ)) = 0 := by
            apply arcsineWindowMean_eq_zero_of_support_le ht
            have hhJ : h ≤ J := (Finset.mem_Icc.mp hh).2
            rcases hk with rfl | rfl <;> push_cast <;> omega
          change roundingS (arcsineWindowMean t h
            (i + k - (h : ℤ) + 1 + (r : ℤ))) = 1
          rw [hm]
          simp [roundingS]
        _ = (h : ℝ) := by simp
    apply sub_eq_zero.mpr
    unfold arcsineLinearCoefficient
    apply Finset.sum_congr rfl
    intro h hh
    rw [hwin h hh 1 (Or.inr rfl),
      show windowSumInt h (fun a => roundingS (arcsineWindowMean t h a))
        (i - (h : ℤ) + 1) = (h : ℝ) from by
          simpa using hwin h hh 0 (Or.inl rfl)]

/-- **Global variation of the actual uncut coefficient.** -/
theorem totalVariation_arcsineLinearCoefficient_le {t : ℝ} (ht : 0 < t) (J : ℕ) :
    totalVariation (arcsineLinearCoefficient t J) ≤ 8 * (J : ℝ) := by
  classical
  let C : ℤ := ⌈2 * t⌉
  let n : ℕ := C.toNat + J + 2
  have hC0 : 0 ≤ C := Int.ceil_nonneg (show 0 ≤ 2 * t by positivity)
  have hCn : ⌈2 * t⌉ + (J : ℤ) + 1 ≤ (n : ℤ) := by
    dsimp [n, C]
    rw [Int.toNat_of_nonneg hC0]
    omega
  have hzero : ∀ i ∉ Finset.Ico (-(n : ℤ)) (n : ℤ),
      |arcsineLinearCoefficient t J (i + 1) - arcsineLinearCoefficient t J i| = 0 := by
    intro i hi
    rw [arcsineLinearCoefficient_step_eq_zero_of_notMem_box ht J n hCn hi, abs_zero]
  rw [totalVariation, tsum_eq_sum (s := Finset.Ico (-(n : ℤ)) (n : ℤ)) hzero]
  have hbox : (n : ℤ) = -(n : ℤ) + ((2 * n : ℕ) : ℤ) := by push_cast; ring
  have hIco : Finset.Ico (-(n : ℤ)) (n : ℤ) =
      Finset.Ico (-(n : ℤ)) (-(n : ℤ) + ((2 * n : ℕ) : ℤ)) :=
    congrArg (fun upper : ℤ => Finset.Ico (-(n : ℤ)) upper) hbox
  rw [hIco, sum_Ico_int_eq_sum_range]
  simpa only [neg_add_cancel_left, Nat.cast_add, Nat.cast_one, Int.cast_add,
    Int.cast_natCast, add_assoc] using
    sum_range_abs_arcsineLinearCoefficient_step_le ht J (-(n : ℤ)) (2 * n)

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- The first difference of the uncut coefficient has finite support. -/
theorem hasFiniteSupport_arcsineLinearCoefficient_step {t : ℝ} (ht : 0 < t) (J : ℕ) :
    Function.HasFiniteSupport (fun i : ℤ =>
      |arcsineLinearCoefficient t J (i + 1) - arcsineLinearCoefficient t J i|) := by
  let C : ℤ := ⌈2 * t⌉
  let n : ℕ := C.toNat + J + 2
  have hC0 : 0 ≤ C := Int.ceil_nonneg (show 0 ≤ 2 * t by positivity)
  have hCn : ⌈2 * t⌉ + (J : ℤ) + 1 ≤ (n : ℤ) := by
    dsimp [n, C]
    rw [Int.toNat_of_nonneg hC0]
    omega
  apply Set.Finite.subset (Finset.Ico (-(n : ℤ)) (n : ℤ)).finite_toSet
  intro i hi
  by_cases hmem : i ∈ Finset.Ico (-(n : ℤ)) (n : ℤ)
  · exact hmem
  · exfalso
    apply hi
    change |arcsineLinearCoefficient t J (i + 1) - arcsineLinearCoefficient t J i| = 0
    rw [arcsineLinearCoefficient_step_eq_zero_of_notMem_box ht J n hCn hmem, abs_zero]

/-- Absolute summability of the uncut coefficient's first difference. -/
theorem summable_abs_arcsineLinearCoefficient_step {t : ℝ} (ht : 0 < t) (J : ℕ) :
    Summable (fun i : ℤ =>
      |arcsineLinearCoefficient t J (i + 1) - arcsineLinearCoefficient t J i|) :=
  summable_of_hasFiniteSupport (hasFiniteSupport_arcsineLinearCoefficient_step ht J)

/-- Restricting a sequence to one integer interval adds at most two endpoint
jumps to its total variation. -/
theorem totalVariation_cutoff_Icc_le (b : ℤ → ℝ) (M : ℝ) (L R : ℤ)
    (hM : 0 ≤ M) (hbM : ∀ i, |b i| ≤ M)
    (hb : Summable (fun i : ℤ => |b (i + 1) - b i|)) :
    totalVariation (fun i => if i ∈ Finset.Icc L R then b i else 0) ≤
      totalVariation b + 2 * M := by
  classical
  let L' : ℤ := L
  let R' : ℤ := R
  let c : ℤ → ℝ := fun i => if i ∈ Finset.Icc L' R' then b i else 0
  let eL : ℤ → ℝ := fun i => if i = L' - 1 then M else 0
  let eR : ℤ → ℝ := fun i => if i = R' then M else 0
  have hc0 : ∀ i ∉ Finset.Icc L' R', c i = 0 := by
    intro i hi
    exact if_neg hi
  have hc : Summable (fun i : ℤ => |c (i + 1) - c i|) := by
    apply summable_of_hasFiniteSupport
    simpa only [Int.cast_one] using
      hasFiniteSupport_abs_shift_sub (Finset.Icc L' R') c hc0 (1 : ℤ)
  have heL : Summable eL := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (Set.finite_singleton (L' - 1))
    intro i hi
    by_cases hi' : i = L' - 1
    · simpa [hi']
    · exfalso
      exact hi (if_neg hi')
  have heR : Summable eR := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (Set.finite_singleton R')
    intro i hi
    by_cases hi' : i = R'
    · simpa [hi']
    · exfalso
      exact hi (if_neg hi')
  have hpoint (i : ℤ) : |c (i + 1) - c i| ≤
      |b (i + 1) - b i| + eL i + eR i := by
    by_cases hi0 : i ∈ Finset.Icc L' R'
    · by_cases hi1 : i + 1 ∈ Finset.Icc L' R'
      · simp only [c, hi0, hi1, if_true]
        have heL0 : 0 ≤ eL i := by dsimp [eL]; split_ifs <;> positivity
        have heR0 : 0 ≤ eR i := by dsimp [eR]; split_ifs <;> positivity
        linarith
      · have hiR : i = R' := by
          simp only [Finset.mem_Icc] at hi0 hi1
          omega
        subst i
        simp only [c, if_pos hi0, if_neg hi1, eR, if_pos rfl, eL]
        rw [zero_sub, abs_neg]
        have hbi := hbM R'
        have hother : 0 ≤ |b (R' + 1) - b R'| + (if R' = L' - 1 then M else 0) := by
          positivity
        linarith
    · by_cases hi1 : i + 1 ∈ Finset.Icc L' R'
      · have hiL : i = L' - 1 := by
          simp only [Finset.mem_Icc] at hi0 hi1
          omega
        subst i
        simp only [c, if_neg hi0, if_pos hi1, eL, if_pos rfl, eR]
        rw [sub_zero]
        have hbi := hbM (L' - 1 + 1)
        have hother : 0 ≤ |b (L' - 1 + 1) - b (L' - 1)| +
            (if L' - 1 = R' then M else 0) := by
          positivity
        linarith
      · simp only [c, hi0, hi1, if_false, sub_self, abs_zero]
        have heL0 : 0 ≤ eL i := by dsimp [eL]; split_ifs <;> positivity
        have heR0 : 0 ≤ eR i := by dsimp [eR]; split_ifs <;> positivity
        positivity
  change (∑' i : ℤ, |c (i + 1) - c i|) ≤ totalVariation b + 2 * M
  calc
    (∑' i : ℤ, |c (i + 1) - c i|) ≤
        ∑' i : ℤ, (|b (i + 1) - b i| + eL i + eR i) :=
      Summable.tsum_le_tsum hpoint hc ((hb.add heL).add heR)
    _ = (∑' i : ℤ, |b (i + 1) - b i|) + (∑' i : ℤ, eL i) + ∑' i : ℤ, eR i := by
      rw [(hb.add heL).tsum_add heR, hb.tsum_add heL]
    _ = totalVariation b + 2 * M := by
      rw [totalVariation]
      dsimp [eL, eR]
      rw [tsum_ite_eq, tsum_ite_eq]
      ring

/-- Global variation of the actual cutoff coefficient: the uncut `8J` bound
plus the two cutoff jumps. -/
theorem totalVariation_arcsineLinearCoefficientCutoff_le {t : ℝ} (ht : 0 < t)
    {J : ℕ} (hJ : 1 ≤ J) (L R : ℤ) :
    totalVariation (arcsineLinearCoefficientCutoff t J L R) ≤
      8 * (J : ℝ) + 4 * (1 + Real.log (J : ℝ)) := by
  let M : ℝ := 2 * (1 + Real.log (J : ℝ))
  have hM : 0 ≤ M := by
    have hlog : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg (by exact_mod_cast hJ)
    dsimp [M]
    linarith
  have H := totalVariation_cutoff_Icc_le (arcsineLinearCoefficient t J)
    M L R hM (fun i => abs_arcsineLinearCoefficient_le ht hJ i)
    (summable_abs_arcsineLinearCoefficient_step ht J)
  change totalVariation (arcsineLinearCoefficientCutoff t J L R) ≤ _
  calc
    _ ≤ totalVariation (arcsineLinearCoefficient t J) + 2 * M := H
    _ ≤ 8 * (J : ℝ) + 2 * M :=
      add_le_add (totalVariation_arcsineLinearCoefficient_le ht J) le_rfl
    _ = 8 * (J : ℝ) + 4 * (1 + Real.log (J : ℝ)) := by dsimp [M]; ring

/-- The cutoff coefficient vanishes outside its defining interval. -/
theorem arcsineLinearCoefficientCutoff_eq_zero_of_notMem
    (t : ℝ) (J : ℕ) (L R : ℤ) {i : ℤ} (hi : i ∉ Finset.Icc L R) :
    arcsineLinearCoefficientCutoff t J L R i = 0 := if_neg hi

/-- The `ℓ¹` support bound for the actual cutoff coefficient. -/
theorem tsum_abs_arcsineLinearCoefficientCutoff_le {t : ℝ} (ht : 0 < t)
    {J : ℕ} (hJ : 1 ≤ J) (L R : ℤ) (hLR : L ≤ R + 1) :
    (∑' i : ℤ, |arcsineLinearCoefficientCutoff t J L R i|) ≤
      2 * (1 + Real.log (J : ℝ)) * ((R : ℝ) + 1 - (L : ℝ)) := by
  classical
  let M : ℝ := 2 * (1 + Real.log (J : ℝ))
  rw [tsum_eq_sum (s := Finset.Icc L R) (fun i hi => by
    rw [arcsineLinearCoefficientCutoff_eq_zero_of_notMem t J L R hi, abs_zero])]
  calc
    (∑ i ∈ Finset.Icc L R, |arcsineLinearCoefficientCutoff t J L R i|) ≤
        (Finset.Icc L R).card • M := by
      apply Finset.sum_le_card_nsmul
      intro i hi
      exact abs_arcsineLinearCoefficientCutoff_le ht hJ L R i
    _ = M * ((R : ℝ) + 1 - (L : ℝ)) := by
      rw [nsmul_eq_mul]
      have hc : ((Finset.Icc L R).card : ℝ) = (R : ℝ) + 1 - (L : ℝ) := by
        exact_mod_cast Int.card_Icc_of_le L R hLR
      rw [hc]
      ring
    _ = 2 * (1 + Real.log (J : ℝ)) * ((R : ℝ) + 1 - (L : ℝ)) := rfl

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- **Coefficient-specific variation/support energy estimate.**  This is the
accepted global `H^(1/2)` theorem instantiated with the actual arcsine
sawtooth coefficient and all of its cutoff hypotheses. -/
theorem hHalfEnergy_arcsineLinearCoefficientCutoff_le {t : ℝ} (ht : 0 < t)
    {J : ℕ} (hJ : 1 ≤ J) (L R : ℤ) (hLR : L ≤ R + 1)
    {K : ℕ} (hK : 1 ≤ K) :
    hHalfEnergy (arcsineLinearCoefficientCutoff t J L R) ≤
      4 * (2 * (1 + Real.log (J : ℝ))) *
          (8 * (J : ℝ) + 4 * (1 + Real.log (J : ℝ))) *
          (1 + Real.log ((K + 1 : ℕ) : ℝ)) +
        16 * (2 * (1 + Real.log (J : ℝ))) *
          ((2 * (1 + Real.log (J : ℝ))) * ((R : ℝ) + 1 - (L : ℝ))) / (K : ℝ) := by
  let M : ℝ := 2 * (1 + Real.log (J : ℝ))
  have hlog : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg (by exact_mod_cast hJ)
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have H := hHalfEnergy_le_variation_support (Finset.Icc L R)
    (arcsineLinearCoefficientCutoff t J L R)
    (fun j hj => arcsineLinearCoefficientCutoff_eq_zero_of_notMem t J L R hj)
    hM (fun i => abs_arcsineLinearCoefficientCutoff_le ht hJ L R i) hK
  have hTV := totalVariation_arcsineLinearCoefficientCutoff_le ht hJ L R
  have hL1 := tsum_abs_arcsineLinearCoefficientCutoff_le ht hJ L R hLR
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  change hHalfEnergy (arcsineLinearCoefficientCutoff t J L R) ≤ _
  calc
    _ ≤ 4 * M * totalVariation (arcsineLinearCoefficientCutoff t J L R) *
          (1 + Real.log ((K + 1 : ℕ) : ℝ)) +
        16 * M * (∑' i : ℤ, |arcsineLinearCoefficientCutoff t J L R i|) / (K : ℝ) := H
    _ ≤ 4 * M * (8 * (J : ℝ) + 4 * (1 + Real.log (J : ℝ))) *
          (1 + Real.log ((K + 1 : ℕ) : ℝ)) +
        16 * M * (M * ((R : ℝ) + 1 - (L : ℝ))) / (K : ℝ) := by
      have hD : 0 ≤ 1 + Real.log ((K + 1 : ℕ) : ℝ) := by positivity
      have hTV0 : 0 ≤ totalVariation (arcsineLinearCoefficientCutoff t J L R) :=
        totalVariation_nonneg _
      have hL10 : 0 ≤ ∑' i : ℤ, |arcsineLinearCoefficientCutoff t J L R i| :=
        tsum_nonneg fun _ => abs_nonneg _
      have hlen : 0 ≤ (R : ℝ) + 1 - (L : ℝ) := by exact_mod_cast (show 0 ≤ R + 1 - L by omega)
      gcongr
    _ = _ := by dsimp [M]

/-- Symmetric-cutoff form with tail scale `N`.  In the paper's regime `J ≤ N`
this is an explicit `O(J log² N)` energy bound for the actual coefficient. -/
theorem hHalfEnergy_arcsineLinearCoefficientCutoff_symmetric_le
    {t : ℝ} (ht : 0 < t) {J N : ℕ} (hJ : 1 ≤ J) (hN : 1 ≤ N) (hJN : J ≤ N) :
    hHalfEnergy (arcsineLinearCoefficientCutoff t J (-(N : ℤ)) (N : ℤ)) ≤
      384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 := by
  let H : ℝ := 1 + Real.log (J : ℝ)
  let L : ℝ := 1 + Real.log (N : ℝ)
  have hJR : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hJN' : (J : ℝ) ≤ (N : ℝ) := by exact_mod_cast hJN
  have hH : 1 ≤ H := by
    dsimp [H]
    have : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg hJR
    linarith
  have hL : 1 ≤ L := by
    dsimp [L]
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNR
    linarith
  have hH0 : 0 ≤ H := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hHJ : H ≤ (J : ℝ) := by
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (J : ℝ) by linarith)
    dsimp [H]
    linarith
  have hHL : H ≤ L := by
    dsimp [H, L]
    exact add_le_add_right (Real.log_le_log (by linarith) hJN') 1
  have hD : 1 + Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * L := by
    have hlog : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
      apply Real.log_le_log (by positivity)
      push_cast
      linarith
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (N : ℝ) ≠ 0)] at hlog
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      norm_num at this ⊢
      linarith
    dsimp [L]
    push_cast at hlog ⊢
    linarith
  have hbase := hHalfEnergy_arcsineLinearCoefficientCutoff_le ht hJ
    (-(N : ℤ)) (N : ℤ) (by omega) hN
  have hH2J : H ^ 2 ≤ (J : ℝ) * H := by
    calc
      H ^ 2 = H * H := by ring
      _ ≤ H * (J : ℝ) := mul_le_mul_of_nonneg_left hHJ hH0
      _ = (J : ℝ) * H := by ring
  have hH2 : H ^ 2 ≤ (J : ℝ) * H * L := by
    calc
      H ^ 2 ≤ (J : ℝ) * H := hH2J
      _ = (J : ℝ) * H * 1 := by ring
      _ ≤ (J : ℝ) * H * L := by gcongr
  have hfirst : 4 * (2 * H) * (8 * (J : ℝ) + 4 * H) *
      (1 + Real.log ((N + 1 : ℕ) : ℝ)) ≤
        128 * (J : ℝ) * H * L + 64 * H ^ 2 * L := by
    calc
      _ = 64 * (J : ℝ) * H * (1 + Real.log ((N + 1 : ℕ) : ℝ)) +
          32 * H ^ 2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by ring
      _ ≤ 128 * (J : ℝ) * H * L + 64 * H ^ 2 * L := by
        have hD0 : 0 ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by positivity
        have hmain : 64 * (J : ℝ) * H * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ≤
            128 * (J : ℝ) * H * L := by
          calc
            _ ≤ 64 * (J : ℝ) * H * (2 * L) := by gcongr
            _ = _ := by ring
        have hcut : 32 * H ^ 2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ≤
            64 * H ^ 2 * L := by
          calc
            _ ≤ 32 * H ^ 2 * (2 * L) := by gcongr
            _ = _ := by ring
        exact add_le_add hmain hcut
  have hsecond0 : 16 * (2 * H) * (2 * H * (2 * (N : ℝ) + 1)) / (N : ℝ) ≤
      192 * H ^ 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    rw [show 16 * (2 * H) * (2 * H * (2 * (N : ℝ) + 1)) / (N : ℝ) =
      (64 * H ^ 2 * (2 * (N : ℝ) + 1)) / (N : ℝ) by ring]
    rw [div_le_iff₀ hNpos]
    nlinarith [sq_nonneg H]
  have hsecond : 16 * (2 * H) * (2 * H * (2 * (N : ℝ) + 1)) / (N : ℝ) ≤
      192 * (J : ℝ) * H * L := by
    exact hsecond0.trans (by
      simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_left hH2 (by norm_num : (0 : ℝ) ≤ 192)))
  change hHalfEnergy (arcsineLinearCoefficientCutoff t J (-(N : ℤ)) (N : ℤ)) ≤ _
  calc
    _ ≤ 4 * (2 * H) * (8 * (J : ℝ) + 4 * H) *
          (1 + Real.log ((N + 1 : ℕ) : ℝ)) +
        16 * (2 * H) * (2 * H * (2 * (N : ℝ) + 1)) / (N : ℝ) := by
      convert hbase using 1 <;> dsimp [H] <;> push_cast <;> ring
    _ ≤ (128 * (J : ℝ) * H * L + 64 * H ^ 2 * L) +
        192 * (J : ℝ) * H * L := add_le_add hfirst hsecond
    _ ≤ (128 * (J : ℝ) * H * L + 64 * (J : ℝ) * H * L) +
        192 * (J : ℝ) * H * L := by
      have hcut : 64 * H ^ 2 * L ≤ 64 * (J : ℝ) * H * L := by
        calc
          _ = (64 * L) * H ^ 2 := by ring
          _ ≤ (64 * L) * ((J : ℝ) * H) :=
            mul_le_mul_of_nonneg_left hH2J (by positivity)
          _ = _ := by ring
      gcongr
    _ = 384 * (J : ℝ) * H * L := by ring
    _ ≤ 384 * (J : ℝ) * L * L := by gcongr
    _ = 384 * (J : ℝ) * L ^ 2 := by ring
    _ = 384 * (J : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 := rfl

end LargestTypicalDegrees
