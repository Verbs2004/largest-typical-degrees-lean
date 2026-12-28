import HHalfEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Logarithmic dual of the Fourier shift

The dual weight `|e^{irθ}-1|²/|θ|` is integrable at the origin, is bounded by
`r²|θ|`, and is bounded away from the origin by `4/|θ|`.  These estimates give
its `1 + 8 log (πr)` bound for `r ≥ 1` on `[-π,π]`.
-/

noncomputable section

open scoped BigOperators Topology
open Filter Set MeasureTheory

namespace LargestTypicalDegrees

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Lipschitz estimate for a Fourier character at a real angle. -/
theorem norm_fourier_sub_one_le (r : ℤ) (θ : ℝ) :
    ‖fourier r (θ : AddCircle (2 * Real.pi)) - 1‖ ≤ |(r : ℝ) * θ| := by
  rw [fourier_real_character]
  simpa only [mul_comm, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := (r : ℝ) * θ))

/-- The dual weight of a character increment. -/
noncomputable def characterDualWeight (r : ℤ) (θ : ℝ) : ℝ :=
  ‖fourier r (θ : AddCircle (2 * Real.pi)) - 1‖ ^ 2 / |θ|

theorem characterDualWeight_nonneg (r : ℤ) (θ : ℝ) : 0 ≤ characterDualWeight r θ := by
  unfold characterDualWeight
  positivity

/-- The central Lipschitz majorant. -/
theorem characterDualWeight_le_sq_mul_abs (r : ℤ) (θ : ℝ) :
    characterDualWeight r θ ≤ (r : ℝ) ^ 2 * |θ| := by
  by_cases hθ : θ = 0
  · subst θ
    simp [characterDualWeight]
  · have hb := norm_fourier_sub_one_le r θ
    have hb2 : ‖fourier r (θ : AddCircle (2 * Real.pi)) - 1‖ ^ 2 ≤
        (|(r : ℝ) * θ|) ^ 2 := by nlinarith [norm_nonneg (fourier r (θ : AddCircle (2 * Real.pi)) - 1)]
    unfold characterDualWeight
    calc
      _ ≤ (|(r : ℝ) * θ|) ^ 2 / |θ| := by gcongr
      _ = (r : ℝ) ^ 2 * |θ| := by
        rw [abs_mul, mul_pow, sq_abs]
        field_simp [hθ]

/-- The exterior majorant, with Lean's `0/0 = 0` convention at the origin. -/
theorem characterDualWeight_le_four_div_abs (r : ℤ) (θ : ℝ) :
    characterDualWeight r θ ≤ 4 / |θ| := by
  unfold characterDualWeight
  rw [norm_fourier_sub_one_sq]
  have hb := shiftWeight_le_four r θ
  exact div_le_div_of_nonneg_right hb (abs_nonneg θ)

/-- The weight is even. -/
theorem characterDualWeight_neg (r : ℤ) (θ : ℝ) :
    characterDualWeight r (-θ) = characterDualWeight r θ := by
  unfold characterDualWeight
  rw [abs_neg, norm_fourier_sub_one_sq, norm_fourier_sub_one_sq, mul_neg, Real.cos_neg]

/-- Integrability on every finite interval, including across the origin. -/
theorem intervalIntegrable_characterDualWeight (r : ℤ) (a b : ℝ) :
    IntervalIntegrable (characterDualWeight r) volume a b := by
  rw [intervalIntegrable_iff, Set.uIoc]
  let C : ℝ := (r : ℝ) ^ 2 * max |a| |b|
  apply MemLp.integrable le_rfl
  apply MemLp.of_bound (p := 1) (C := C)
  · unfold characterDualWeight
    have hnum : Measurable (fun θ : ℝ =>
        ‖fourier r (θ : AddCircle (2 * Real.pi)) - 1‖ ^ 2) := by fun_prop
    exact (hnum.div (by fun_prop : Measurable fun θ : ℝ => |θ|)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_uIoc)] with θ hθ
    have habs : |θ| ≤ max |a| |b| := by
      rcases Set.mem_uIoc.mp hθ with h | h
      · rw [abs_le]
        constructor <;> nlinarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b,
          le_max_left |a| |b|, le_max_right |a| |b|]
      · rw [abs_le]
        constructor <;> nlinarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b,
          le_max_left |a| |b|, le_max_right |a| |b|]
    rw [Real.norm_of_nonneg (characterDualWeight_nonneg r θ)]
    exact (characterDualWeight_le_sq_mul_abs r θ).trans
      (mul_le_mul_of_nonneg_left habs (sq_nonneg _))

/-- An even integrable function doubles on any symmetric interval. -/
theorem integral_neg_self_of_even (f : ℝ → ℝ) (a : ℝ) (heven : ∀ x, f (-x) = f x)
    (hfleft : IntervalIntegrable f volume (-a) 0)
    (hfright : IntervalIntegrable f volume 0 a) :
    (∫ x in (-a)..a, f x) = 2 * ∫ x in 0..a, f x := by
  have hleft : (∫ x in (-a)..0, f x) = ∫ x in 0..a, f x := by
    calc
      (∫ x in (-a)..0, f x) = ∫ x in (-a)..0, f (-x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact (heven x).symm
      _ = ∫ x in 0..a, f x := by
        simpa using (intervalIntegral.integral_comp_neg (a := -a) (b := 0) f)
  calc
    (∫ x in (-a)..a, f x) = (∫ x in (-a)..0, f x) + ∫ x in 0..a, f x :=
      (intervalIntegral.integral_add_adjacent_intervals hfleft hfright).symm
    _ = 2 * ∫ x in 0..a, f x := by rw [hleft]; ring

/-- On a symmetric interval, the central bound integrates to `r²a²`. -/
theorem integral_characterDualWeight_neg_self_le (r : ℤ) {a : ℝ} (ha : 0 < a) :
    (∫ θ in (-a)..a, characterDualWeight r θ) ≤ (r : ℝ) ^ 2 * a ^ 2 := by
  have hfull := intervalIntegrable_characterDualWeight r (-a) a
  have hzero : (0 : ℝ) ∈ Set.uIcc (-a) a := by
    rw [Set.uIcc_of_le (by linarith : -a ≤ a)]
    exact ⟨by linarith, by linarith⟩
  have hleft : IntervalIntegrable (characterDualWeight r) volume (-a) 0 :=
    hfull.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hzero)
  have hright : IntervalIntegrable (characterDualWeight r) volume 0 a :=
    hfull.mono_set (Set.uIcc_subset_uIcc hzero Set.right_mem_uIcc)
  have hdouble : (∫ θ in (-a)..a, characterDualWeight r θ) =
      2 * ∫ θ in 0..a, characterDualWeight r θ :=
    integral_neg_self_of_even (characterDualWeight r) a (characterDualWeight_neg r) hleft hright
  rw [hdouble]
  have hmono : (∫ θ in 0..a, characterDualWeight r θ) ≤
      ∫ θ in 0..a, (r : ℝ) ^ 2 * θ := by
    apply intervalIntegral.integral_mono_on ha.le hright
    · exact (by fun_prop : Continuous fun θ : ℝ => (r : ℝ) ^ 2 * θ).intervalIntegrable _ _
    · intro θ hθ
      simpa only [abs_of_nonneg hθ.1] using characterDualWeight_le_sq_mul_abs r θ
  calc
    2 * ∫ θ in 0..a, characterDualWeight r θ ≤ 2 * ∫ θ in 0..a, (r : ℝ) ^ 2 * θ :=
      mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ = (r : ℝ) ^ 2 * a ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring

/-- Exterior estimate on a strictly positive interval. -/
theorem integral_characterDualWeight_pos_le_four_log (r : ℤ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    (∫ θ in a..b, characterDualWeight r θ) ≤ 4 * Real.log (b / a) := by
  have hcont : ContinuousOn (fun θ : ℝ => 4 / θ) (Set.Icc a b) := by
    apply continuousOn_const.div continuousOn_id
    intro θ hθ
    exact ne_of_gt (lt_of_lt_of_le ha hθ.1)
  have hmono : (∫ θ in a..b, characterDualWeight r θ) ≤ ∫ θ in a..b, 4 / θ := by
    apply intervalIntegral.integral_mono_on hab
    · exact intervalIntegrable_characterDualWeight r a b
    · exact hcont.intervalIntegrable_of_Icc hab
    · intro θ hθ
      simpa only [abs_of_pos (lt_of_lt_of_le ha hθ.1)] using
        characterDualWeight_le_four_div_abs r θ
  calc
    (∫ θ in a..b, characterDualWeight r θ) ≤ ∫ θ in a..b, 4 / θ := hmono
    _ = 4 * Real.log (b / a) := by
      rw [show (fun θ : ℝ => 4 / θ) = (fun θ => 4 * θ⁻¹) by
        funext θ
        rw [div_eq_mul_inv]]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb]

/-- **Logarithmic dual estimate.**  For integer `r ≥ 1`, the character-dual
integral on `[-π,π]` is at most `1 + 8 log (πr)`. -/
theorem integral_characterDualWeight_neg_pi_pi_le (r : ℤ) (hr : 1 ≤ r) :
    (∫ θ in (-Real.pi)..Real.pi, characterDualWeight r θ) ≤
      1 + 8 * Real.log (Real.pi * (r : ℝ)) := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  let a : ℝ := (r : ℝ)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    exact (inv_le_one₀ (by linarith : 0 < (r : ℝ))).2 hrR
  have haπ : a ≤ Real.pi := by
    have hp := Real.pi_gt_three
    linarith
  have hdoubleFull : (∫ θ in (-Real.pi)..Real.pi, characterDualWeight r θ) =
      2 * ∫ θ in 0..Real.pi, characterDualWeight r θ := by
    apply integral_neg_self_of_even
    · exact characterDualWeight_neg r
    · exact intervalIntegrable_characterDualWeight r _ _
    · exact intervalIntegrable_characterDualWeight r _ _
  have hdoubleCentral : (∫ θ in (-a)..a, characterDualWeight r θ) =
      2 * ∫ θ in 0..a, characterDualWeight r θ := by
    apply integral_neg_self_of_even
    · exact characterDualWeight_neg r
    · exact intervalIntegrable_characterDualWeight r _ _
    · exact intervalIntegrable_characterDualWeight r _ _
  have hcentral : 2 * (∫ θ in 0..a, characterDualWeight r θ) ≤ 1 := by
    rw [← hdoubleCentral]
    have H := integral_characterDualWeight_neg_self_le r ha
    have hcalc : (r : ℝ) ^ 2 * a ^ 2 = 1 := by
      dsimp [a]
      field_simp [ne_of_gt hrpos]
    rw [hcalc] at H
    exact H
  have hsplit : (∫ θ in 0..Real.pi, characterDualWeight r θ) =
      (∫ θ in 0..a, characterDualWeight r θ) +
        ∫ θ in a..Real.pi, characterDualWeight r θ := by
    rw [intervalIntegral.integral_add_adjacent_intervals]
    · exact intervalIntegrable_characterDualWeight r _ _
    · exact intervalIntegrable_characterDualWeight r _ _
  have houter : (∫ θ in a..Real.pi, characterDualWeight r θ) ≤
      4 * Real.log (Real.pi * (r : ℝ)) := by
    have H := integral_characterDualWeight_pos_le_four_log r ha Real.pi_pos haπ
    have harg : Real.pi / a = Real.pi * (r : ℝ) := by
      dsimp [a]
      field_simp [ne_of_gt hrpos]
    rw [harg] at H
    exact H
  rw [hdoubleFull, hsplit]
  have houter2 := mul_le_mul_of_nonneg_left houter (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith

end LargestTypicalDegrees
