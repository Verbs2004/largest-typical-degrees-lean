import RandomizedRoundingDevelopment
import ReferenceIntegrals

open scoped BigOperators Topology
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees.RandomizedRounding

/-- A measurable function with a global real norm bound is integrable on every
bounded interval. -/
theorem intervalIntegrable_of_measurable_bound {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  apply Measure.integrableOn_of_bounded (by simp [Real.volume_uIoc])
    hf.aestronglyMeasurable
  exact Eventually.of_forall hC

/-- The adjacent-integer rounding weights are the values of the unit tent
kernel at the integers.  This formulation makes continuity and reflection
immediate. -/
theorem roundMass_eq_tent (x : ℝ) (z : ℤ) :
    roundMass x z = max (1 - |x - (z : ℝ)|) 0 := by
  by_cases hz : z = ⌊x⌋
  · subst z
    rw [roundMass, if_pos rfl]
    have hx : x - (⌊x⌋ : ℝ) = Int.fract x := (Int.self_sub_floor x).symm
    rw [hx, abs_of_nonneg (Int.fract_nonneg x),
      max_eq_left (by linarith [Int.fract_lt_one x] : 0 ≤ 1 - Int.fract x)]
  by_cases hz' : z = ⌊x⌋ + 1
  · subst z
    rw [roundMass, if_neg hz, if_pos rfl]
    have hx : x - ((⌊x⌋ + 1 : ℤ) : ℝ) = Int.fract x - 1 := by
      unfold Int.fract
      push_cast
      ring
    rw [hx, abs_of_nonpos (by linarith [Int.fract_lt_one x] : Int.fract x - 1 ≤ 0)]
    rw [show -(Int.fract x - 1) = 1 - Int.fract x by ring]
    rw [show 1 - (1 - Int.fract x) = Int.fract x by ring,
      max_eq_left (Int.fract_nonneg x)]
  rw [roundMass, if_neg hz, if_neg hz']
  have hout : 1 ≤ |x - (z : ℝ)| := by
    rcases lt_or_gt_of_ne hz with hlo | hhi
    · have hzle : z + 1 ≤ ⌊x⌋ := by omega
      have hzle' : (z : ℝ) + 1 ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hzle
      have hx := Int.floor_le x
      rw [abs_of_nonneg (by linarith : 0 ≤ x - (z : ℝ))]
      linarith
    · have hzge : ⌊x⌋ + 1 < z := by
        by_contra h
        have : z = ⌊x⌋ + 1 := by omega
        exact hz' this
      have hzge' : (⌊x⌋ : ℝ) + 2 ≤ (z : ℝ) := by
        have : ⌊x⌋ + 2 ≤ z := by omega
        exact_mod_cast this
      have hx := Int.lt_floor_add_one x
      rw [abs_of_nonpos (by linarith : x - (z : ℝ) ≤ 0)]
      linarith
  rw [max_eq_right (by linarith : 1 - |x - (z : ℝ)| ≤ 0)]

@[simp] theorem roundMass_neg (x : ℝ) (z : ℤ) :
    roundMass (-x) (-z) = roundMass x z := by
  rw [roundMass_eq_tent, roundMass_eq_tent]
  congr 2
  push_cast
  rw [show -x - -(z : ℝ) = -(x - (z : ℝ)) by ring, abs_neg]

theorem continuous_roundMass (z : ℤ) : Continuous (fun x => roundMass x z) := by
  simp_rw [roundMass_eq_tent]
  fun_prop

theorem roundMass_le_one (x : ℝ) (z : ℤ) : roundMass x z ≤ 1 := by
  rw [roundMass_eq_tent]
  exact max_le (by linarith [abs_nonneg (x - (z : ℝ))]) (by norm_num)

theorem measurable_roundMass_comp {f : ℝ → ℝ} (hf : Measurable f) (z : ℤ) :
    Measurable (fun a => roundMass (f a) z) := by
  exact (continuous_roundMass z).measurable.comp hf

/-- A common integer box containing the rounding supports of all real numbers
in `[-R,R]`. -/
noncomputable def roundingBoxRadius (R : ℝ) : ℕ := ⌈|R|⌉₊ + 1

theorem roundMass_eq_zero_of_abs_gt {x : ℝ} {z : ℤ}
    (h : |R| + 1 < |(z : ℝ)|) (hx : |x| ≤ |R|) : roundMass x z = 0 := by
  rw [roundMass_eq_tent, max_eq_right]
  have htri : |(z : ℝ)| - |x| ≤ |x - (z : ℝ)| := by
    simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (z : ℝ) x
  linarith

theorem roundMass_eq_zero_of_notMem_roundingBox {R x : ℝ} {z : ℤ}
    (hz : z ∉ lawBox (roundingBoxRadius R)) (hx : |x| ≤ |R|) :
    roundMass x z = 0 := by
  rw [mem_lawBox] at hz
  have hR : |R| ≤ (⌈|R|⌉₊ : ℝ) := Nat.le_ceil _
  have hR0 : 0 ≤ (⌈|R|⌉₊ : ℝ) := by positivity
  have hnot : ¬ (-((⌈|R|⌉₊ + 1 : ℕ) : ℤ) ≤ z ∧ z ≤ ((⌈|R|⌉₊ + 1 : ℕ) : ℤ)) := by
    simpa [roundingBoxRadius] using hz
  have habs : (⌈|R|⌉₊ : ℝ) + 1 < |(z : ℝ)| := by
    rcases not_and_or.mp hnot with hlo | hhi
    · have hlo' : z < -((⌈|R|⌉₊ + 1 : ℕ) : ℤ) := lt_of_not_ge hlo
      have hzreal : (z : ℝ) < -((⌈|R|⌉₊ : ℝ) + 1) := by exact_mod_cast hlo'
      rw [abs_of_neg (by linarith : (z : ℝ) < 0)]
      linarith
    · have hhi' : ((⌈|R|⌉₊ + 1 : ℕ) : ℤ) < z := lt_of_not_ge hhi
      have hzreal : (⌈|R|⌉₊ : ℝ) + 1 < (z : ℝ) := by exact_mod_cast hhi'
      rw [abs_of_pos (by linarith : 0 < (z : ℝ))]
      exact hzreal
  exact roundMass_eq_zero_of_abs_gt (by linarith) hx

end LargestTypicalDegrees.RandomizedRounding

namespace LargestTypicalDegrees.RandomizedRounding

/-- Normalized average over angles in `[0,π]`. -/
noncomputable def angleAverage (f : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ a in 0..Real.pi, f a

theorem angleAverage_nonneg {f : ℝ → ℝ} (hf : ∀ a ∈ Set.uIcc (0 : ℝ) Real.pi, 0 ≤ f a) :
    0 ≤ angleAverage f := by
  unfold angleAverage
  apply mul_nonneg (by positivity)
  apply integral_nonneg Real.pi_pos.le
  intro a ha
  apply hf
  simpa [Set.uIcc_of_le Real.pi_pos.le] using ha

theorem angleAverage_const (c : ℝ) : angleAverage (fun _ => c) = c := by
  unfold angleAverage
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

theorem angleAverage_mul_const (f : ℝ → ℝ) (c : ℝ) :
    angleAverage (fun a => f a * c) = angleAverage f * c := by
  unfold angleAverage
  rw [intervalIntegral.integral_mul_const]
  ring

theorem angleAverage_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 Real.pi) :
    angleAverage (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, angleAverage (f i) := by
  unfold angleAverage
  rw [intervalIntegral.integral_finsetSum hf, Finset.mul_sum]

theorem angleAverage_reflect (f : ℝ → ℝ) :
    angleAverage (fun a => f (Real.pi - a)) = angleAverage f := by
  unfold angleAverage
  rw [intervalIntegral.integral_comp_sub_left]
  simp

/-- The integer radius common to all rounding laws obtained from `2*t*cos a`. -/
noncomputable def arcsineRoundingRadius (t : ℝ) : ℕ := roundingBoxRadius (2 * t)

theorem abs_two_mul_cos_le (t a : ℝ) : |2 * t * Real.cos a| ≤ |2 * t| := by
  rw [abs_mul]
  have h := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one a) (abs_nonneg (2 * t))
  simpa using h

theorem mem_roundingBox_of_abs_le {R : ℝ} {z : ℤ}
    (hz : |(z : ℝ)| ≤ |R| + 1) : z ∈ lawBox (roundingBoxRadius R) := by
  rw [mem_lawBox]
  have hR : |R| ≤ (⌈|R|⌉₊ : ℝ) := Nat.le_ceil _
  have hz' := (abs_le.mp hz)
  have hlo : -(((roundingBoxRadius R : ℕ) : ℤ) : ℝ) ≤ (z : ℝ) := by
    unfold roundingBoxRadius
    push_cast
    linarith
  have hhi : (z : ℝ) ≤ (((roundingBoxRadius R : ℕ) : ℤ) : ℝ) := by
    unfold roundingBoxRadius
    push_cast
    linarith
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

theorem abs_floor_le (x : ℝ) : |(⌊x⌋ : ℝ)| ≤ |x| + 1 := by
  apply abs_le.mpr
  have hlo := Int.sub_one_lt_floor x
  have hhi := Int.floor_le x
  have habs := abs_le.mp (le_refl |x|)
  constructor <;> push_cast at * <;> linarith

theorem abs_floor_add_one_le (x : ℝ) : |((⌊x⌋ + 1 : ℤ) : ℝ)| ≤ |x| + 1 := by
  apply abs_le.mpr
  have hlo := Int.lt_floor_add_one x
  have hhi := Int.floor_le x
  have habs := abs_le.mp (le_refl |x|)
  constructor <;> push_cast at * <;> linarith

theorem round_pair_subset_roundingBox {R x : ℝ} (hx : |x| ≤ |R|) :
    ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ) ⊆ lawBox (roundingBoxRadius R) := by
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact mem_roundingBox_of_abs_le ((abs_floor_le x).trans (by linarith))
  · exact mem_roundingBox_of_abs_le ((abs_floor_add_one_le x).trans (by linarith))

theorem sum_roundMass_roundingBox {R x : ℝ} (hx : |x| ≤ |R|) (f : ℤ → ℝ) :
    (∑ z ∈ lawBox (roundingBoxRadius R), roundMass x z * f z) =
      expect (roundLaw x) f := by
  rw [expect_roundLaw]
  have hne : ⌊x⌋ ≠ ⌊x⌋ + 1 := by omega
  calc
    _ = ∑ z ∈ ({⌊x⌋, ⌊x⌋ + 1} : Finset ℤ), roundMass x z * f z := by
      symm
      apply Finset.sum_subset (round_pair_subset_roundingBox hx)
      intro z hzbox hz
      have hz1 : z ≠ ⌊x⌋ := by simpa using fun h => hz (by simp [h])
      have hz2 : z ≠ ⌊x⌋ + 1 := by simpa using fun h => hz (by simp [h])
      simp [roundMass, hz1, hz2]
    _ = _ := by rw [Finset.sum_pair hne]; simp [roundMass]

/-- The mixture of the adjacent-integer rounding laws at `2*t*cos A`, with
`A` uniform on `[0,π]`. -/
noncomputable def arcsineRoundMass (t : ℝ) (z : ℤ) : ℝ :=
  angleAverage (fun a => roundMass (2 * t * Real.cos a) z)

theorem intervalIntegrable_roundMass_cos (t : ℝ) (z : ℤ) :
    IntervalIntegrable (fun a => roundMass (2 * t * Real.cos a) z) volume 0 Real.pi := by
  apply Continuous.intervalIntegrable
  exact (continuous_roundMass z).comp (by fun_prop)

/-- The actual bounded integer law obtained by randomized rounding of the
arcsine cosine variable. -/
noncomputable def arcsineRoundedLaw (t : ℝ) : BoundedLaw where
  radius := arcsineRoundingRadius t
  mass := arcsineRoundMass t
  mass_nonneg := by
    intro z
    apply angleAverage_nonneg
    intro a ha
    exact roundMass_nonneg _ _
  mass_eq_zero := by
    intro z hz
    unfold arcsineRoundMass angleAverage
    have hzero : (fun a => roundMass (2 * t * Real.cos a) z) = fun _ => 0 := by
      funext a
      apply roundMass_eq_zero_of_notMem_roundingBox (R := 2 * t)
      · simpa [arcsineRoundingRadius] using hz
      · exact abs_two_mul_cos_le t a
    rw [hzero]
    simp
  mass_sum := by
    change (∑ z ∈ lawBox (arcsineRoundingRadius t), arcsineRoundMass t z) = 1
    simp only [arcsineRoundMass]
    rw [← angleAverage_sum]
    · calc
        _ = angleAverage (fun _ => 1) := by
          congr 1
          funext a
          have h := sum_roundMass_roundingBox (R := 2 * t)
            (x := 2 * t * Real.cos a) (abs_two_mul_cos_le t a) (fun _ => 1)
          simpa [arcsineRoundingRadius, expect_const] using h
        _ = 1 := angleAverage_const 1
    · intro z hz
      exact intervalIntegrable_roundMass_cos t z

@[simp] theorem arcsineRoundedLaw_radius (t : ℝ) :
    (arcsineRoundedLaw t).radius = arcsineRoundingRadius t := rfl

@[simp] theorem arcsineRoundedLaw_mass (t : ℝ) :
    (arcsineRoundedLaw t).mass = arcsineRoundMass t := rfl

/-- Finite expectations against the mixture are the corresponding angle
averages of conditional rounding expectations. -/
theorem expect_arcsineRoundedLaw (t : ℝ) (f : ℤ → ℝ) :
    expect (arcsineRoundedLaw t) f =
      angleAverage (fun a => expect (roundLaw (2 * t * Real.cos a)) f) := by
  unfold expect
  simp only [arcsineRoundedLaw_radius, arcsineRoundedLaw_mass]
  calc
    _ = ∑ z ∈ lawBox (arcsineRoundingRadius t),
        angleAverage (fun a => roundMass (2 * t * Real.cos a) z * f z) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [angleAverage_mul_const]
      rfl
    _ = angleAverage (fun a => ∑ z ∈ lawBox (arcsineRoundingRadius t),
        roundMass (2 * t * Real.cos a) z * f z) := by
      rw [angleAverage_sum]
      intro z hz
      exact (intervalIntegrable_roundMass_cos t z).mul_const (f z)
    _ = _ := by
      congr 1
      funext a
      exact sum_roundMass_roundingBox (R := 2 * t) (abs_two_mul_cos_le t a) f

/-- Reflection of the cosine on `[0,π]` makes the arcsine-rounded law symmetric. -/
theorem arcsineRoundMass_neg (t : ℝ) (z : ℤ) :
    arcsineRoundMass t (-z) = arcsineRoundMass t z := by
  unfold arcsineRoundMass
  calc
    _ = angleAverage (fun a => roundMass (2 * t * Real.cos (Real.pi - a)) (-z)) :=
      (angleAverage_reflect (fun a => roundMass (2 * t * Real.cos a) (-z))).symm
    _ = _ := by
      congr 1
      funext a
      rw [Real.cos_pi_sub]
      convert roundMass_neg (2 * t * Real.cos a) z using 1 <;> ring

theorem symmetric_arcsineRoundedLaw (t : ℝ) : Symmetric (arcsineRoundedLaw t) := by
  intro z
  exact arcsineRoundMass_neg t z

end LargestTypicalDegrees.RandomizedRounding
