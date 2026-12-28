import RoundingError

open scoped BigOperators Topology
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees.RandomizedRounding

/-- Independent randomized rounding on a common finite box. -/
noncomputable def pairRoundSum (R x y : ℝ) (F : ℤ → ℤ → ℝ) : ℝ :=
  ∑ z ∈ lawBox (roundingBoxRadius R), ∑ z' ∈ lawBox (roundingBoxRadius R),
    roundMass x z * roundMass y z' * F z z'

/-- The centered difference between the two independent rounding errors. -/
noncomputable def roundCentered (x y : ℝ) (z z' : ℤ) : ℝ :=
  ((z : ℝ) - x) - ((z' : ℝ) - y)

theorem expect_const_mul_left (L : BoundedLaw) (c : ℝ) (f : ℤ → ℝ) :
    expect L (fun z => c * f z) = c * expect L f := by
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  ring

theorem pairRoundSum_eq_nested {R x y : ℝ} (hx : |x| ≤ |R|) (hy : |y| ≤ |R|)
    (F : ℤ → ℤ → ℝ) :
    pairRoundSum R x y F = ∑ z ∈ lawBox (roundingBoxRadius R),
      roundMass x z * expect (roundLaw y) (F z) := by
  unfold pairRoundSum
  apply Finset.sum_congr rfl
  intro z hz
  calc
    _ = roundMass x z * (∑ z' ∈ lawBox (roundingBoxRadius R),
        roundMass y z' * F z z') := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z' hz'
      ring
    _ = _ := by rw [sum_roundMass_roundingBox hy]

theorem pairRoundSum_const {R x y : ℝ} (hx : |x| ≤ |R|) (hy : |y| ≤ |R|)
    (c : ℝ) : pairRoundSum R x y (fun _ _ => c) = c := by
  rw [pairRoundSum_eq_nested hx hy]
  simp only [expect_const]
  rw [sum_roundMass_roundingBox hx]
  exact expect_const (roundLaw x) c

theorem pairRoundSum_centered {R x y : ℝ} (hx : |x| ≤ |R|) (hy : |y| ≤ |R|) :
    pairRoundSum R x y (roundCentered x y) = 0 := by
  rw [pairRoundSum_eq_nested hx hy]
  have hyE (z : ℤ) : expect (roundLaw y) (roundCentered x y z) = (z : ℝ) - x := by
    unfold roundCentered
    rw [expect_sub, expect_const, expect_sub, expect_roundLaw_id, expect_const]
    ring
  simp_rw [hyE]
  rw [sum_roundMass_roundingBox hx]
  rw [expect_sub, expect_roundLaw_id, expect_const]
  ring

theorem pairRoundSum_const_mul (R x y : ℝ) (c : ℝ) (F : ℤ → ℤ → ℝ) :
    pairRoundSum R x y (fun z z' => c * F z z') = c * pairRoundSum R x y F := by
  unfold pairRoundSum
  calc
    _ = ∑ z ∈ lawBox (roundingBoxRadius R), c *
        ∑ z' ∈ lawBox (roundingBoxRadius R),
          roundMass x z * roundMass y z' * F z z' := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z' hz'
      ring
    _ = _ := by rw [Finset.mul_sum]

theorem pairRoundSum_sub (R x y : ℝ) (F G : ℤ → ℤ → ℝ) :
    pairRoundSum R x y (fun z z' => F z z' - G z z') =
      pairRoundSum R x y F - pairRoundSum R x y G := by
  unfold pairRoundSum
  simp_rw [mul_sub, Finset.sum_sub_distrib]

theorem pairRoundSum_product (R x y : ℝ) (F : ℤ → ℤ → ℝ) :
    pairRoundSum R x y F =
      ∑ q ∈ (lawBox (roundingBoxRadius R)).product (lawBox (roundingBoxRadius R)),
        roundMass x q.1 * roundMass y q.2 * F q.1 q.2 := by
  unfold pairRoundSum
  exact (Finset.sum_product' (lawBox (roundingBoxRadius R))
    (lawBox (roundingBoxRadius R)) (fun z z' =>
      roundMass x z * roundMass y z' * F z z')).symm

/-- A bound needed only where both rounding weights are nonzero. -/
theorem abs_pairRoundSum_le {R x y : ℝ} (hx : |x| ≤ |R|) (hy : |y| ≤ |R|)
    {F : ℤ → ℤ → ℝ} {C : ℝ}
    (hC : ∀ z z', roundMass x z ≠ 0 → roundMass y z' ≠ 0 → |F z z'| ≤ C) :
    |pairRoundSum R x y F| ≤ C := by
  rw [pairRoundSum_product]
  calc
    _ ≤ ∑ q ∈ (lawBox (roundingBoxRadius R)).product (lawBox (roundingBoxRadius R)),
        |roundMass x q.1 * roundMass y q.2 * F q.1 q.2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ (lawBox (roundingBoxRadius R)).product (lawBox (roundingBoxRadius R)),
        roundMass x q.1 * roundMass y q.2 * C := by
      apply Finset.sum_le_sum
      intro q hq
      rw [abs_mul, abs_mul, abs_of_nonneg (roundMass_nonneg _ _),
        abs_of_nonneg (roundMass_nonneg _ _)]
      by_cases h1 : roundMass x q.1 = 0
      · simp [h1]
      by_cases h2 : roundMass y q.2 = 0
      · simp [h2]
      exact mul_le_mul_of_nonneg_left (hC q.1 q.2 h1 h2)
        (mul_nonneg (roundMass_nonneg _ _) (roundMass_nonneg _ _))
    _ = C := by
      have h := pairRoundSum_const hx hy C
      rw [pairRoundSum_product] at h
      exact h

theorem roundedPairSum_eq_pairRoundSum (t : ℝ) (F : ℤ → ℤ → ℝ) (a b : ℝ) :
    roundedPairSum t F a b = pairRoundSum (2 * t)
      (2 * t * Real.cos a) (2 * t * Real.cos b) F := by
  unfold roundedPairSum pairRoundSum arcsineRoundingRadius
  exact Finset.sum_product' (lawBox (roundingBoxRadius (2 * t)))
    (lawBox (roundingBoxRadius (2 * t))) (fun z z' =>
      roundMass (2 * t * Real.cos a) z * roundMass (2 * t * Real.cos b) z' * F z z')

theorem continuous_roundedPairSum (t : ℝ) (F : ℤ → ℤ → ℝ) :
    Continuous (Function.uncurry (roundedPairSum t F)) := by
  unfold roundedPairSum Function.uncurry
  apply continuous_finsetSum
  intro q hq
  exact (((continuous_roundMass q.1).comp
    (continuous_const.mul (Real.continuous_cos.comp continuous_fst))).mul
    ((continuous_roundMass q.2).comp
    (continuous_const.mul (Real.continuous_cos.comp continuous_snd)))).mul continuous_const

theorem abs_pairAngleAverage_le {F : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : ∀ a b, |F a b| ≤ C) : |pairAngleAverage F| ≤ C := by
  have hinner (a : ℝ) : |∫ b in 0..Real.pi, F a b| ≤ C * Real.pi := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := Real.pi) (C := C) (f := F a) (by
        intro b hb
        simpa only [Real.norm_eq_abs] using hC a b)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] using h
  have houter : |∫ a in 0..Real.pi, ∫ b in 0..Real.pi, F a b| ≤
      (C * Real.pi) * Real.pi := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := Real.pi) (C := C * Real.pi)
      (f := fun a => ∫ b in 0..Real.pi, F a b) (by
        intro a ha
        simpa only [Real.norm_eq_abs] using hinner a)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] using h
  unfold pairAngleAverage
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.pi ^ 2)]
  calc
    _ ≤ (1 / Real.pi ^ 2) * ((C * Real.pi) * Real.pi) :=
      mul_le_mul_of_nonneg_left houter (by positivity)
    _ = C := by field_simp [Real.pi_ne_zero]

theorem pairAngleAverage_sub_of_continuous (F G : ℝ → ℝ → ℝ)
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G)) :
    pairAngleAverage (fun a b => F a b - G a b) =
      pairAngleAverage F - pairAngleAverage G := by
  have hFi (a : ℝ) : IntervalIntegrable (F a) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact hF.comp (continuous_const.prodMk continuous_id)
  have hGi (a : ℝ) : IntervalIntegrable (G a) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact hG.comp (continuous_const.prodMk continuous_id)
  have hFo : IntervalIntegrable (fun a => ∫ b in 0..Real.pi, F a b) volume 0 Real.pi :=
    (continuous_inner_intervalIntegral hF).intervalIntegrable _ _
  have hGo : IntervalIntegrable (fun a => ∫ b in 0..Real.pi, G a b) volume 0 Real.pi :=
    (continuous_inner_intervalIntegral hG).intervalIntegrable _ _
  unfold pairAngleAverage
  simp_rw [intervalIntegral.integral_sub (hFi _) (hGi _)]
  rw [intervalIntegral.integral_sub hFo hGo]
  ring

end LargestTypicalDegrees.RandomizedRounding

namespace LargestTypicalDegrees.RandomizedRounding

theorem pairRoundSum_add (R x y : ℝ) (F G : ℤ → ℤ → ℝ) :
    pairRoundSum R x y (fun z z' => F z z' + G z z') =
      pairRoundSum R x y F + pairRoundSum R x y G := by
  unfold pairRoundSum
  simp_rw [mul_add, Finset.sum_add_distrib]

theorem abs_sub_lt_one_of_roundMass_ne_zero {x : ℝ} {z : ℤ}
    (hm : roundMass x z ≠ 0) : |x - (z : ℝ)| < 1 := by
  rw [roundMass_eq_tent] at hm
  by_contra h
  have hle : 1 ≤ |x - (z : ℝ)| := le_of_not_gt h
  have hz : max (1 - |x - (z : ℝ)|) 0 = 0 := max_eq_right (by linarith)
  exact hm hz

theorem roundCentered_eq_cast (x y : ℝ) (z z' : ℤ) :
    ((z - z' : ℤ) : ℝ) - (x - y) = roundCentered x y z z' := by
  unfold roundCentered
  push_cast
  ring

theorem abs_roundCentered_le_two {x y : ℝ} {z z' : ℤ}
    (hz : |x - (z : ℝ)| ≤ 1) (hz' : |y - (z' : ℝ)| ≤ 1) :
    |roundCentered x y z z'| ≤ 2 := by
  unfold roundCentered
  have hz1 : |(z : ℝ) - x| ≤ 1 := by rwa [abs_sub_comm]
  have hz2 : |(z' : ℝ) - y| ≤ 1 := by rwa [abs_sub_comm]
  exact (abs_sub _ _).trans (by linarith)

theorem abs_cast_sub_le {R x y : ℝ} {z z' : ℤ}
    (hx : |x| ≤ |R|) (hy : |y| ≤ |R|)
    (hz : |x - (z : ℝ)| ≤ 1) (hz' : |y - (z' : ℝ)| ≤ 1) :
    |((z - z' : ℤ) : ℝ)| ≤ 2 * |R| + 4 := by
  have he : |((z - z' : ℤ) : ℝ) - (x - y)| ≤ 2 := by
    rw [roundCentered_eq_cast]
    exact abs_roundCentered_le_two hz hz'
  have h0 : |x - y| ≤ 2 * |R| := by
    calc
      _ ≤ |x| + |y| := abs_sub _ _
      _ ≤ 2 * |R| := by linarith
  calc
    |((z - z' : ℤ) : ℝ)| ≤ |((z - z' : ℤ) : ℝ) - (x - y)| + |x - y| := by
      simpa using abs_sub_le ((z - z' : ℤ) : ℝ) (x - y) 0
    _ ≤ 2 * |R| + 4 := by linarith

/-- Conditional second-moment comparison, with a loss of at most four. -/
theorem abs_pairRoundSum_second_sub_le {R x y : ℝ}
    (hx : |x| ≤ |R|) (hy : |y| ≤ |R|) :
    |pairRoundSum R x y (fun z z' => ((z - z' : ℤ) : ℝ) ^ 2) - (x - y) ^ 2| ≤ 4 := by
  have hdecomp :
      pairRoundSum R x y (fun z z' => ((z - z' : ℤ) : ℝ) ^ 2) - (x - y) ^ 2 =
        pairRoundSum R x y (fun z z' => (roundCentered x y z z') ^ 2) := by
    have hfun : (fun z z' => ((z - z' : ℤ) : ℝ) ^ 2 - (x - y) ^ 2) =
        (fun z z' => (roundCentered x y z z') ^ 2 +
          2 * (x - y) * roundCentered x y z z') := by
      funext z z'
      unfold roundCentered
      push_cast
      ring
    calc
      _ = pairRoundSum R x y (fun z z' => ((z - z' : ℤ) : ℝ) ^ 2 - (x - y) ^ 2) := by
        rw [pairRoundSum_sub, pairRoundSum_const hx hy]
      _ = pairRoundSum R x y (fun z z' => (roundCentered x y z z') ^ 2 +
          2 * (x - y) * roundCentered x y z z') := by rw [hfun]
      _ = _ := by
        rw [pairRoundSum_add, pairRoundSum_const_mul, pairRoundSum_centered hx hy]
        ring
  rw [hdecomp]
  apply abs_pairRoundSum_le hx hy
  intro z z' hz hz'
  have hzx := (abs_sub_lt_one_of_roundMass_ne_zero hz).le
  have hzy := (abs_sub_lt_one_of_roundMass_ne_zero hz').le
  have he := abs_roundCentered_le_two hzx hzy
  rw [abs_of_nonneg (sq_nonneg _)]
  have he' := abs_le.mp he
  nlinarith

/-- Conditional absolute-moment comparison, with a loss of at most two. -/
theorem abs_pairRoundSum_abs_sub_le {R x y : ℝ}
    (hx : |x| ≤ |R|) (hy : |y| ≤ |R|) :
    |pairRoundSum R x y (fun z z' => |((z - z' : ℤ) : ℝ)|) - (|x - y|)| ≤ 2 := by
  have hdecomp :
      pairRoundSum R x y (fun z z' => |((z - z' : ℤ) : ℝ)|) - |x - y| =
        pairRoundSum R x y (fun z z' => |((z - z' : ℤ) : ℝ)| - |x - y|) := by
    rw [pairRoundSum_sub, pairRoundSum_const hx hy]
  rw [hdecomp]
  apply abs_pairRoundSum_le hx hy
  intro z z' hz hz'
  have hzx := (abs_sub_lt_one_of_roundMass_ne_zero hz).le
  have hzy := (abs_sub_lt_one_of_roundMass_ne_zero hz').le
  calc
    |(|((z - z' : ℤ) : ℝ)| - |x - y|)| ≤ |((z - z' : ℤ) : ℝ) - (x - y)| :=
      abs_abs_sub_abs_le _ _
    _ = |roundCentered x y z z'| := by rw [roundCentered_eq_cast]
    _ ≤ 2 := abs_roundCentered_le_two hzx hzy

/-- Conditional comparison for the full logarithmic second-order function. -/
theorem abs_pairRoundSum_psi_sub_le {R x y : ℝ}
    (hx : |x| ≤ |R|) (hy : |y| ≤ |R|) :
    |pairRoundSum R x y (fun z z' => referencePsi ((z - z' : ℤ) : ℝ)) -
      referencePsi (x - y)| ≤ 200 + 2 * Real.log (2 * |R| + 4) := by
  let M := 2 * |R| + 4
  have hdecomp :
      pairRoundSum R x y (fun z z' => referencePsi ((z - z' : ℤ) : ℝ)) -
        referencePsi (x - y) =
      pairRoundSum R x y (fun z z' =>
        referencePsi ((z - z' : ℤ) : ℝ) - referencePsi (x - y) -
          referencePsiDeriv (x - y) * roundCentered x y z z') := by
    have hlin : pairRoundSum R x y (fun z z' =>
        referencePsiDeriv (x - y) * roundCentered x y z z') = 0 := by
      rw [pairRoundSum_const_mul, pairRoundSum_centered hx hy, mul_zero]
    calc
      _ = pairRoundSum R x y (fun z z' => referencePsi ((z - z' : ℤ) : ℝ)) -
          pairRoundSum R x y (fun _ _ => referencePsi (x - y)) -
          pairRoundSum R x y (fun z z' =>
            referencePsiDeriv (x - y) * roundCentered x y z z') := by
        rw [pairRoundSum_const hx hy, hlin]
        ring
      _ = _ := by rw [pairRoundSum_sub, pairRoundSum_sub]
  rw [hdecomp]
  apply abs_pairRoundSum_le hx hy
  intro z z' hz hz'
  have hzx := (abs_sub_lt_one_of_roundMass_ne_zero hz).le
  have hzy := (abs_sub_lt_one_of_roundMass_ne_zero hz').le
  have he : |roundCentered x y z z'| ≤ 2 := abs_roundCentered_le_two hzx hzy
  have h0M : |x - y| ≤ M := by
    calc
      _ ≤ |x| + |y| := abs_sub _ _
      _ ≤ M := by dsimp [M]; linarith
  have hxM : |((z - z' : ℤ) : ℝ)| ≤ M := abs_cast_sub_le hx hy hzx hzy
  have hM1 : 1 ≤ M := by
    have hR := abs_nonneg R
    dsimp [M]
    linarith
  have hrem := referencePsi_remainder_le (x₀ := x - y)
    (x := ((z - z' : ℤ) : ℝ)) (M := M) hM1 h0M hxM (by
      rwa [roundCentered_eq_cast])
  simpa only [roundCentered_eq_cast, M] using hrem

end LargestTypicalDegrees.RandomizedRounding
