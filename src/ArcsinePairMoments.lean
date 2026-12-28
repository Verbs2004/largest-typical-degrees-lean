import ArcsineProfileLaw

open scoped BigOperators Topology
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees.RandomizedRounding

/-- Normalized iterated integral over two independent angles in `[0,π]`. -/
noncomputable def pairAngleAverage (F : ℝ → ℝ → ℝ) : ℝ :=
  (1 / Real.pi ^ 2) * ∫ a in 0..Real.pi, ∫ b in 0..Real.pi, F a b

theorem angleAverage_const_mul (f : ℝ → ℝ) (c : ℝ) :
    angleAverage (fun a => c * f a) = c * angleAverage f := by
  unfold angleAverage
  rw [intervalIntegral.integral_const_mul]
  ring

theorem angleAverage_pair (F : ℝ → ℝ → ℝ) :
    angleAverage (fun a => angleAverage (F a)) = pairAngleAverage F := by
  unfold angleAverage pairAngleAverage
  simp_rw [intervalIntegral.integral_const_mul]
  field_simp [Real.pi_ne_zero]

theorem angleAverage_product (f g : ℝ → ℝ) :
    angleAverage f * angleAverage g = pairAngleAverage (fun a b => f a * g b) := by
  calc
    _ = angleAverage (fun a => f a * angleAverage g) :=
      (angleAverage_mul_const f (angleAverage g)).symm
    _ = angleAverage (fun a => angleAverage (fun b => f a * g b)) := by
      congr 1
      funext a
      exact (angleAverage_const_mul g (f a)).symm
    _ = _ := angleAverage_pair _

theorem pairAngleAverage_mul_const (F : ℝ → ℝ → ℝ) (c : ℝ) :
    pairAngleAverage (fun a b => F a b * c) = pairAngleAverage F * c := by
  unfold pairAngleAverage
  simp_rw [intervalIntegral.integral_mul_const]
  ring

theorem pairAngleAverage_sum {ι : Type*} (s : Finset ι) (G : ι → ℝ → ℝ → ℝ)
    (hinner : ∀ q ∈ s, ∀ a, IntervalIntegrable (G q a) volume 0 Real.pi)
    (houter : ∀ q ∈ s, IntervalIntegrable
      (fun a => ∫ b in 0..Real.pi, G q a b) volume 0 Real.pi) :
    pairAngleAverage (fun a b => ∑ q ∈ s, G q a b) =
      ∑ q ∈ s, pairAngleAverage (G q) := by
  unfold pairAngleAverage
  have hswap (a : ℝ) : (∫ b in 0..Real.pi, ∑ q ∈ s, G q a b) =
      ∑ q ∈ s, ∫ b in 0..Real.pi, G q a b := by
    apply intervalIntegral.integral_finsetSum
    intro q hq
    exact hinner q hq a
  simp_rw [hswap]
  rw [intervalIntegral.integral_finsetSum houter, Finset.mul_sum]

/-- The conditional independent-rounding sum on the common support box. -/
noncomputable def roundedPairSum (t : ℝ) (F : ℤ → ℤ → ℝ) (a b : ℝ) : ℝ :=
  ∑ q ∈ (lawBox (arcsineRoundingRadius t)).product (lawBox (arcsineRoundingRadius t)),
    roundMass (2 * t * Real.cos a) q.1 * roundMass (2 * t * Real.cos b) q.2 * F q.1 q.2

/-- The independent difference moments of the arcsine mixture are the angle
integrals of the corresponding conditional independent-rounding sums. -/
theorem pairExpect_arcsineRoundedLaw (t : ℝ) (F : ℤ → ℤ → ℝ) :
    pairExpect (arcsineRoundedLaw t) F =
      pairAngleAverage (roundedPairSum t F) := by
  let N := lawBox (arcsineRoundingRadius t)
  let G : ℤ × ℤ → ℝ → ℝ → ℝ := fun q a b =>
    roundMass (2 * t * Real.cos a) q.1 * roundMass (2 * t * Real.cos b) q.2 * F q.1 q.2
  have hinner (q : ℤ × ℤ) (hq : q ∈ N.product N) (a : ℝ) :
      IntervalIntegrable (G q a) volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact (continuous_const.mul ((continuous_roundMass q.2).comp (by fun_prop))).mul
      continuous_const
  have hinner_eval (q : ℤ × ℤ) :
      (fun a => ∫ b in 0..Real.pi, G q a b) = fun a =>
        roundMass (2 * t * Real.cos a) q.1 * F q.1 q.2 *
          (∫ b in 0..Real.pi, roundMass (2 * t * Real.cos b) q.2) := by
    funext a
    dsimp [G]
    calc
      _ = ∫ b in 0..Real.pi, roundMass (2 * t * Real.cos a) q.1 *
          (roundMass (2 * t * Real.cos b) q.2 * F q.1 q.2) := by
        apply integral_congr
        intro b hb
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
        ring
  have houter (q : ℤ × ℤ) (hq : q ∈ N.product N) :
      IntervalIntegrable (fun a => ∫ b in 0..Real.pi, G q a b) volume 0 Real.pi := by
    rw [hinner_eval]
    apply Continuous.intervalIntegrable
    exact ((continuous_roundMass q.1).comp (by fun_prop)).mul continuous_const |>.mul
      continuous_const
  unfold pairExpect
  simp only [arcsineRoundedLaw_radius, arcsineRoundedLaw_mass]
  rw [← Finset.sum_product']
  change (∑ q ∈ N.product N, arcsineRoundMass t q.1 * arcsineRoundMass t q.2 * F q.1 q.2) = _
  calc
    _ = ∑ q ∈ N.product N, pairAngleAverage (G q) := by
      apply Finset.sum_congr rfl
      intro q hq
      dsimp [G]
      unfold arcsineRoundMass
      rw [angleAverage_product, ← pairAngleAverage_mul_const]
    _ = pairAngleAverage (fun a b => ∑ q ∈ N.product N, G q a b) :=
      (pairAngleAverage_sum (N.product N) G hinner houter).symm
    _ = _ := by rfl

/-- `y² log |y|`, with the conventional value zero at zero. -/
noncomputable def logSecond (y : ℝ) : ℝ := y ^ 2 * Real.log |y|

theorem logSecond_eq_abs_mul (y : ℝ) :
    logSecond y = |y| * (|y| * Real.log |y|) := by
  unfold logSecond
  rw [← sq_abs y]
  ring

theorem continuous_logSecond : Continuous logSecond := by
  have h : Continuous (fun y : ℝ => |y| * Real.log |y|) :=
    Real.continuous_mul_log.comp continuous_abs
  have hc : Continuous (fun y : ℝ => |y| * (|y| * Real.log |y|)) :=
    continuous_abs.mul h
  apply hc.congr
  intro y
  exact (logSecond_eq_abs_mul y).symm

/-- The continuous second logarithmic difference moment. -/
noncomputable def continuousDiffLogSecondMoment (t : ℝ) : ℝ :=
  pairAngleAverage (fun a b => logSecond (2 * t * (Real.cos a - Real.cos b)))

/-- The continuous absolute difference moment. -/
noncomputable def continuousDiffAbsMoment (t : ℝ) : ℝ :=
  pairAngleAverage (fun a b => |2 * t * (Real.cos a - Real.cos b)|)

/-- The continuous squared difference moment. -/
noncomputable def continuousDiffSecondMoment (t : ℝ) : ℝ :=
  pairAngleAverage (fun a b => (2 * t * (Real.cos a - Real.cos b)) ^ 2)

theorem continuousDiffSecondMoment_eq (t : ℝ) :
    continuousDiffSecondMoment t = 4 * t ^ 2 := by
  exact reference_second_moment t

end LargestTypicalDegrees.RandomizedRounding
