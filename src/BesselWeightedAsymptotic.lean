/-
The weighted Bessel-square sum has leading term `a / π` and bounded error.
-/
import BesselLeading

set_option maxHeartbeats 1000000

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory

namespace LargestTypicalDegrees

/-- The exact telescoping value `T₀` in the Poissonized mean argument. -/
noncomputable def besselT0 (a : ℝ) : ℝ :=
  a ^ 2 / 2 * (besselJ 0 a ^ 2 + besselJ 1 a ^ 2) -
    a / 2 * besselJ 0 a * besselJ 1 a

lemma besselT0_eq_weighted_sum (a : ℝ) :
    (∑' k : ℕ, (k + 1 : ℝ) * besselJ (k + 1) a ^ 2) = besselT0 a := by
  rw [besselT0, tsum_besselJ_weighted_sq]

lemma besselT0_sub_pi_leading :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a → |besselT0 a - a / Real.pi| ≤ C := by
  obtain ⟨C0, hC0, h0⟩ := besselJ_zero_leading_bigO
  obtain ⟨C1, hC1, h1⟩ := besselJ_one_leading_bigO
  let K : ℝ := Real.sqrt (2 / Real.pi)
  let M0 : ℝ := 2 * K + C0
  let M1 : ℝ := 2 * K + C1
  have hK : 0 < K := by dsimp [K]; positivity
  have hM0 : 0 < M0 := by dsimp [M0]; positivity
  have hM1 : 0 < M1 := by dsimp [M1]; positivity
  refine ⟨(C0 * M0 + C1 * M1) / 2 + (C0 * K + C1 * K + C0 * C1) / 2 + 1 / Real.pi,
    by positivity, ?_⟩
  intro a ha1
  have ha : 0 < a := zero_lt_one.trans_le ha1
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsa1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.2 ha1
  let L0 : ℝ := Real.sqrt (2 / (Real.pi * a)) * Real.cos (a - Real.pi / 4)
  let L1 : ℝ := Real.sqrt (2 / (Real.pi * a)) * Real.sin (a - Real.pi / 4)
  have hL0 : besselJ 0 a - L0 = besselJ 0 a -
      Real.sqrt (2 / (Real.pi * a)) * Real.cos (a - Real.pi / 4) := rfl
  have hL1 : besselJ 1 a - L1 = besselJ 1 a -
      Real.sqrt (2 / (Real.pi * a)) * Real.sin (a - Real.pi / 4) := rfl
  have he0 : |besselJ 0 a - L0| ≤ C0 / (a * Real.sqrt a) := h0 a ha1
  have he1 : |besselJ 1 a - L1| ≤ C1 / (a * Real.sqrt a) := h1 a ha1
  have hsqrt : Real.sqrt (2 / (Real.pi * a)) = K / Real.sqrt a := by
    dsimp [K]
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul Real.pi_pos.le]
    rw [← div_div, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  have hL0bound : |L0| ≤ K / Real.sqrt a := by
    dsimp [L0]
    rw [abs_mul, hsqrt, abs_of_nonneg (by positivity : 0 ≤ K / Real.sqrt a)]
    simpa using mul_le_mul_of_nonneg_left (a := K / Real.sqrt a)
      (Real.abs_cos_le_one (a - Real.pi / 4)) (by positivity)
  have hL1bound : |L1| ≤ K / Real.sqrt a := by
    dsimp [L1]
    rw [abs_mul, hsqrt, abs_of_nonneg (by positivity : 0 ≤ K / Real.sqrt a)]
    simpa using mul_le_mul_of_nonneg_left (a := K / Real.sqrt a)
      (Real.abs_sin_le_one (a - Real.pi / 4)) (by positivity)
  have he0' : C0 / (a * Real.sqrt a) ≤ C0 / Real.sqrt a := by
    apply div_le_div_of_nonneg_left hC0.le hsa
    nlinarith [mul_le_mul_of_nonneg_left hsa1 ha.le]
  have he1' : C1 / (a * Real.sqrt a) ≤ C1 / Real.sqrt a := by
    apply div_le_div_of_nonneg_left hC1.le hsa
    nlinarith [mul_le_mul_of_nonneg_left hsa1 ha.le]
  have hJ0plus : |besselJ 0 a + L0| ≤ M0 / Real.sqrt a := by
    have htri : |besselJ 0 a + L0| ≤ |besselJ 0 a - L0| + 2 * |L0| := by
      calc
        |besselJ 0 a + L0| = |(besselJ 0 a - L0) + 2 * L0| := by ring_nf
        _ ≤ |(besselJ 0 a - L0)| + |2 * L0| := abs_add_le _ _
        _ = |besselJ 0 a - L0| + 2 * |L0| := by rw [abs_mul]; norm_num
    calc
      |besselJ 0 a + L0| ≤ |besselJ 0 a - L0| + 2 * |L0| := htri
      _ ≤ C0 / Real.sqrt a + 2 * (K / Real.sqrt a) :=
        add_le_add (he0.trans he0') (mul_le_mul_of_nonneg_left hL0bound (by norm_num))
      _ = M0 / Real.sqrt a := by dsimp [M0]; ring
  have hJ1plus : |besselJ 1 a + L1| ≤ M1 / Real.sqrt a := by
    have htri : |besselJ 1 a + L1| ≤ |besselJ 1 a - L1| + 2 * |L1| := by
      calc
        |besselJ 1 a + L1| = |(besselJ 1 a - L1) + 2 * L1| := by ring_nf
        _ ≤ |(besselJ 1 a - L1)| + |2 * L1| := abs_add_le _ _
        _ = |besselJ 1 a - L1| + 2 * |L1| := by rw [abs_mul]; norm_num
    calc
      |besselJ 1 a + L1| ≤ |besselJ 1 a - L1| + 2 * |L1| := htri
      _ ≤ C1 / Real.sqrt a + 2 * (K / Real.sqrt a) :=
        add_le_add (he1.trans he1') (mul_le_mul_of_nonneg_left hL1bound (by norm_num))
      _ = M1 / Real.sqrt a := by dsimp [M1]; ring
  have hsq0 : |besselJ 0 a ^ 2 - L0 ^ 2| ≤ C0 * M0 / a ^ 2 := by
    have heq : besselJ 0 a ^ 2 - L0 ^ 2 = (besselJ 0 a - L0) * (besselJ 0 a + L0) := by ring
    rw [heq, abs_mul]
    calc
      |besselJ 0 a - L0| * |besselJ 0 a + L0| ≤
          (C0 / (a * Real.sqrt a)) * (M0 / Real.sqrt a) :=
        mul_le_mul he0 hJ0plus (abs_nonneg _) (by positivity)
      _ = C0 * M0 / a ^ 2 := by
        field_simp [ne_of_gt ha, ne_of_gt hsa]
        nlinarith
  have hsq1 : |besselJ 1 a ^ 2 - L1 ^ 2| ≤ C1 * M1 / a ^ 2 := by
    have heq : besselJ 1 a ^ 2 - L1 ^ 2 = (besselJ 1 a - L1) * (besselJ 1 a + L1) := by ring
    rw [heq, abs_mul]
    calc
      |besselJ 1 a - L1| * |besselJ 1 a + L1| ≤
          (C1 / (a * Real.sqrt a)) * (M1 / Real.sqrt a) :=
        mul_le_mul he1 hJ1plus (abs_nonneg _) (by positivity)
      _ = C1 * M1 / a ^ 2 := by
        field_simp [ne_of_gt ha, ne_of_gt hsa]
        nlinarith
  have hsquares : |(besselJ 0 a ^ 2 + besselJ 1 a ^ 2) - (L0 ^ 2 + L1 ^ 2)| ≤
      (C0 * M0 + C1 * M1) / a ^ 2 := by
    calc
      |(besselJ 0 a ^ 2 + besselJ 1 a ^ 2) - (L0 ^ 2 + L1 ^ 2)| =
          |(besselJ 0 a ^ 2 - L0 ^ 2) + (besselJ 1 a ^ 2 - L1 ^ 2)| := by ring_nf
      _ ≤ |besselJ 0 a ^ 2 - L0 ^ 2| + |besselJ 1 a ^ 2 - L1 ^ 2| := abs_add_le _ _
      _ ≤ C0 * M0 / a ^ 2 + C1 * M1 / a ^ 2 := add_le_add hsq0 hsq1
      _ = (C0 * M0 + C1 * M1) / a ^ 2 := by ring
  have hprod0 : |(besselJ 0 a - L0) * L1| ≤ C0 * K / a ^ 2 := by
    rw [abs_mul]
    calc
      |besselJ 0 a - L0| * |L1| ≤ (C0 / (a * Real.sqrt a)) * (K / Real.sqrt a) :=
        mul_le_mul he0 hL1bound (abs_nonneg _) (by positivity)
      _ = C0 * K / a ^ 2 := by
        field_simp [ne_of_gt ha, ne_of_gt hsa]
        nlinarith
  have hprod1 : |L0 * (besselJ 1 a - L1)| ≤ C1 * K / a ^ 2 := by
    rw [abs_mul]
    calc
      |L0| * |besselJ 1 a - L1| ≤ (K / Real.sqrt a) * (C1 / (a * Real.sqrt a)) :=
        mul_le_mul hL0bound he1 (abs_nonneg _) (by positivity)
      _ = C1 * K / a ^ 2 := by
        field_simp [ne_of_gt ha, ne_of_gt hsa]
        nlinarith
  have hprod2 : |(besselJ 0 a - L0) * (besselJ 1 a - L1)| ≤ C0 * C1 / a ^ 3 := by
    rw [abs_mul]
    calc
      |besselJ 0 a - L0| * |besselJ 1 a - L1| ≤
          (C0 / (a * Real.sqrt a)) * (C1 / (a * Real.sqrt a)) :=
        mul_le_mul he0 he1 (abs_nonneg _) (by positivity)
      _ = C0 * C1 / a ^ 3 := by
        field_simp [ne_of_gt ha, ne_of_gt hsa]
        nlinarith
  have hprod : |besselJ 0 a * besselJ 1 a - L0 * L1| ≤
      (C0 * K + C1 * K + C0 * C1) / a ^ 2 := by
    have heq : besselJ 0 a * besselJ 1 a - L0 * L1 =
        (besselJ 0 a - L0) * L1 + L0 * (besselJ 1 a - L1) +
          (besselJ 0 a - L0) * (besselJ 1 a - L1) := by ring
    rw [heq]
    calc
      |(besselJ 0 a - L0) * L1 + L0 * (besselJ 1 a - L1) +
          (besselJ 0 a - L0) * (besselJ 1 a - L1)| ≤
        |(besselJ 0 a - L0) * L1 + L0 * (besselJ 1 a - L1)| +
          |(besselJ 0 a - L0) * (besselJ 1 a - L1)| := abs_add_le _ _
      _ ≤ (|(besselJ 0 a - L0) * L1| + |L0 * (besselJ 1 a - L1)|) +
          |(besselJ 0 a - L0) * (besselJ 1 a - L1)| := by
        exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ C0 * K / a ^ 2 + C1 * K / a ^ 2 + C0 * C1 / a ^ 3 :=
        add_le_add (add_le_add hprod0 hprod1) hprod2
      _ ≤ (C0 * K + C1 * K + C0 * C1) / a ^ 2 := by
        have hC : 0 ≤ C0 * C1 / a ^ 3 := by positivity
        have hle : C0 * C1 / a ^ 3 ≤ C0 * C1 / a ^ 2 := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith
        ring_nf at hle ⊢
        nlinarith
  have hLsum : L0 ^ 2 + L1 ^ 2 = 2 / (Real.pi * a) := by
    have hc := Real.cos_sq_add_sin_sq (a - Real.pi / 4)
    dsimp [L0, L1]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 / (Real.pi * a))]
    linear_combination (2 / (Real.pi * a)) * hc
  have hLprod : L0 * L1 = (2 / (Real.pi * a)) *
      Real.cos (a - Real.pi / 4) * Real.sin (a - Real.pi / 4) := by
    calc
      L0 * L1 = (Real.sqrt (2 / (Real.pi * a))) ^ 2 *
          Real.cos (a - Real.pi / 4) * Real.sin (a - Real.pi / 4) := by
        dsimp [L0, L1]
        ring
      _ = (2 / (Real.pi * a)) * Real.cos (a - Real.pi / 4) *
          Real.sin (a - Real.pi / 4) := by
        rw [Real.sq_sqrt (by positivity : 0 ≤ 2 / (Real.pi * a))]
  have hdecomp : besselT0 a - a / Real.pi =
      a ^ 2 / 2 * ((besselJ 0 a ^ 2 + besselJ 1 a ^ 2) - (L0 ^ 2 + L1 ^ 2)) -
        a / 2 * (besselJ 0 a * besselJ 1 a - L0 * L1) - a / 2 * (L0 * L1) := by
    dsimp [besselT0]
    rw [hLsum]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hdecomp]
  have hterm0 : |a ^ 2 / 2 * ((besselJ 0 a ^ 2 + besselJ 1 a ^ 2) - (L0 ^ 2 + L1 ^ 2))| ≤
      (C0 * M0 + C1 * M1) / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / 2)]
    calc
      a ^ 2 / 2 * |(besselJ 0 a ^ 2 + besselJ 1 a ^ 2) - (L0 ^ 2 + L1 ^ 2)| ≤
          a ^ 2 / 2 * ((C0 * M0 + C1 * M1) / a ^ 2) := by
        exact mul_le_mul_of_nonneg_left hsquares (by positivity)
      _ = (C0 * M0 + C1 * M1) / 2 := by field_simp [ne_of_gt ha]
  have hterm1 : |a / 2 * (besselJ 0 a * besselJ 1 a - L0 * L1)| ≤
      (C0 * K + C1 * K + C0 * C1) / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < a / 2)]
    calc
      a / 2 * |besselJ 0 a * besselJ 1 a - L0 * L1| ≤
          a / 2 * ((C0 * K + C1 * K + C0 * C1) / a ^ 2) := by
        exact mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ a / 2 * ((C0 * K + C1 * K + C0 * C1) / a) := by
        have hnon : 0 ≤ C0 * K + C1 * K + C0 * C1 := by positivity
        have hdiv : (C0 * K + C1 * K + C0 * C1) / a ^ 2 ≤
            (C0 * K + C1 * K + C0 * C1) / a :=
          div_le_div_of_nonneg_left hnon ha (by nlinarith)
        exact mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (C0 * K + C1 * K + C0 * C1) / 2 := by field_simp [ne_of_gt ha]
  have hterm2 : |a / 2 * (L0 * L1)| ≤ 1 / Real.pi := by
    rw [hLprod]
    have hc : a / 2 * ((2 / (Real.pi * a)) * Real.cos (a - Real.pi / 4) *
        Real.sin (a - Real.pi / 4)) =
        Real.cos (a - Real.pi / 4) * Real.sin (a - Real.pi / 4) / Real.pi := by
      field_simp [ne_of_gt ha, Real.pi_ne_zero]
    rw [hc, abs_div, abs_of_pos Real.pi_pos, abs_mul]
    calc
      |Real.cos (a - Real.pi / 4)| * |Real.sin (a - Real.pi / 4)| / Real.pi ≤
          1 * 1 / Real.pi := by
        apply div_le_div_of_nonneg_right _ Real.pi_pos.le
        exact mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
          (abs_nonneg _) (by norm_num)
      _ = 1 / Real.pi := by ring
  calc
    |a ^ 2 / 2 * ((besselJ 0 a ^ 2 + besselJ 1 a ^ 2) - (L0 ^ 2 + L1 ^ 2)) -
        a / 2 * (besselJ 0 a * besselJ 1 a - L0 * L1) - a / 2 * (L0 * L1)| ≤
      |a ^ 2 / 2 * ((besselJ 0 a ^ 2 + besselJ 1 a ^ 2) - (L0 ^ 2 + L1 ^ 2)) -
        a / 2 * (besselJ 0 a * besselJ 1 a - L0 * L1)| + |a / 2 * (L0 * L1)| :=
      abs_sub _ _
    _ ≤ (|a ^ 2 / 2 * ((besselJ 0 a ^ 2 + besselJ 1 a ^ 2) - (L0 ^ 2 + L1 ^ 2))| +
        |a / 2 * (besselJ 0 a * besselJ 1 a - L0 * L1)|) + |a / 2 * (L0 * L1)| := by
      exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ ((C0 * M0 + C1 * M1) / 2 + (C0 * K + C1 * K + C0 * C1) / 2) + 1 / Real.pi :=
      add_le_add (add_le_add hterm0 hterm1) hterm2
    _ = (C0 * M0 + C1 * M1) / 2 + (C0 * K + C1 * K + C0 * C1) / 2 + 1 / Real.pi := by ring

end LargestTypicalDegrees
