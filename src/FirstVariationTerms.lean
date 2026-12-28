/- The three summable pieces of the randomized-rounding first variation. -/
import RoundingBounds
import AngleAverage

open scoped BigOperators Topology Real
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

noncomputable def continuousLogTerm (t : ℝ) (i : ℤ) (θ : ℝ) : ℝ :=
  Real.log |(i : ℝ) - 2 * t * Real.cos θ|

noncomputable def roundedPotentialTerm (t : ℝ) (i : ℤ) (θ : ℝ) : ℝ :=
  roundedLogDistance i (2 * t * Real.cos θ)

noncomputable def nearRoundedTerm (t : ℝ) (i : ℤ) (θ : ℝ) : ℝ :=
  if |(i : ℝ) - 2 * t * Real.cos θ| ≤ 2 then roundedPotentialTerm t i θ else 0

noncomputable def nearSignedLogTerm (t : ℝ) (i : ℤ) (θ : ℝ) : ℝ :=
  if |(i : ℝ) - 2 * t * Real.cos θ| ≤ 2 then continuousLogTerm t i θ else 0

noncomputable def nearLogTerm (t : ℝ) (i : ℤ) (θ : ℝ) : ℝ :=
  if |(i : ℝ) - 2 * t * Real.cos θ| ≤ 2 then
    nearWindowLog (i : ℝ) (2 * t * Real.cos θ) else 0

noncomputable def farRoundingError (t : ℝ) (i : ℤ) (θ : ℝ) : ℝ :=
  if 2 < |(i : ℝ) - 2 * t * Real.cos θ| then
    roundedPotentialTerm t i θ - continuousLogTerm t i θ else 0

noncomputable def farRoundingMajorant (t : ℝ) (i : ℤ) (θ : ℝ) : ℝ :=
  if 2 < |(i : ℝ) - 2 * t * Real.cos θ| then
    2 / ((i : ℝ) - 2 * t * Real.cos θ) ^ 2 else 0

noncomputable def fullRoundingError (t : ℝ) (i : ℤ) (θ : ℝ) : ℝ :=
  roundedPotentialTerm t i θ - continuousLogTerm t i θ

/-- A scale dominating every logarithm occurring at a fixed integer site. -/
noncomputable def roundingLogScale (t : ℝ) (i : ℤ) : ℝ := |(i : ℝ)| + 2 * t + 2

theorem one_le_roundingLogScale {t : ℝ} (ht : 0 < t) (i : ℤ) :
    1 ≤ roundingLogScale t i := by
  unfold roundingLogScale
  have := abs_nonneg (i : ℝ)
  linarith

theorem abs_two_mul_mul_cos_le {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    |2 * t * Real.cos θ| ≤ 2 * t := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * t)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one θ)

theorem abs_floor_sub_le_one (x : ℝ) : |(⌊x⌋ : ℝ) - x| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

theorem abs_floor_succ_sub_le_one (x : ℝ) : |(((⌊x⌋ + 1 : ℤ) : ℝ) - x)| ≤ 1 := by
  rw [abs_le]
  push_cast
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

theorem log_le_log_of_one_le {x B : ℝ} (hB : 1 ≤ B) (hx0 : 0 ≤ x) (hx : x ≤ B) :
    Real.log x ≤ Real.log B := by
  by_cases h0 : x = 0
  · subst x
    simp only [Real.log_zero]
    exact Real.log_nonneg hB
  · exact Real.log_le_log (lt_of_le_of_ne hx0 (Ne.symm h0)) hx

theorem continuousLogTerm_le_log_scale {t : ℝ} (ht : 0 < t) (i : ℤ) (θ : ℝ) :
    continuousLogTerm t i θ ≤ Real.log (roundingLogScale t i) := by
  apply log_le_log_of_one_le (one_le_roundingLogScale ht i) (abs_nonneg _)
  have hdist : |(i : ℝ) - 2 * t * Real.cos θ| ≤ |(i : ℝ)| + 2 * t := by
    calc
      _ ≤ |(i : ℝ)| + |2 * t * Real.cos θ| := by
        simpa using abs_sub_le (i : ℝ) 0 (2 * t * Real.cos θ)
      _ ≤ _ := by linarith [abs_two_mul_mul_cos_le ht θ]
  unfold roundingLogScale
  linarith

theorem roundedPotentialTerm_nonneg (t : ℝ) (i : ℤ) (θ : ℝ) :
    0 ≤ roundedPotentialTerm t i θ := roundedLogDistance_nonneg _ _

theorem roundedPotentialTerm_le_log_scale {t : ℝ} (ht : 0 < t) (i : ℤ) (θ : ℝ) :
    roundedPotentialTerm t i θ ≤ Real.log (roundingLogScale t i) := by
  let x := 2 * t * Real.cos θ
  have hx : |x| ≤ 2 * t := abs_two_mul_mul_cos_le ht θ
  have hscale := one_le_roundingLogScale ht i
  have hd (z : ℤ) (hz : |(z : ℝ) - x| ≤ 1) :
      |(i : ℝ) - (z : ℝ)| ≤ roundingLogScale t i := by
    calc
      _ ≤ |(i : ℝ) - x| + |x - (z : ℝ)| := abs_sub_le _ _ _
      _ = |(i : ℝ) - x| + |(z : ℝ) - x| := by rw [abs_sub_comm x]
      _ ≤ (|(i : ℝ)| + |x|) + 1 := by
        have h0 : |(i : ℝ) - x| ≤ |(i : ℝ)| + |x| := by simpa using abs_sub_le (i : ℝ) 0 x
        linarith
      _ ≤ roundingLogScale t i := by
        unfold roundingLogScale
        linarith
  have hlog (z : ℤ) (hz : |(z : ℝ) - x| ≤ 1) :
      Real.log |(i : ℝ) - (z : ℝ)| ≤ Real.log (roundingLogScale t i) :=
    log_le_log_of_one_le hscale (abs_nonneg _) (hd z hz)
  have hr0 := Int.fract_nonneg x
  have hr1 := (Int.fract_lt_one x).le
  calc
    roundedPotentialTerm t i θ =
        (1 - Int.fract x) * Real.log |(i : ℝ) - (⌊x⌋ : ℝ)| +
          Int.fract x * Real.log |(i : ℝ) - ((⌊x⌋ + 1 : ℤ) : ℝ)| := rfl
    _ ≤ (1 - Int.fract x) * Real.log (roundingLogScale t i) +
          Int.fract x * Real.log (roundingLogScale t i) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hlog _ (abs_floor_sub_le_one x)) (by linarith))
        (mul_le_mul_of_nonneg_left (hlog _ (abs_floor_succ_sub_le_one x)) hr0)
    _ = Real.log (roundingLogScale t i) := by ring

theorem measurable_roundedPotentialTerm (t : ℝ) (i : ℤ) :
    Measurable (roundedPotentialTerm t i) := by
  have hm : Measurable (fun θ : ℝ => ⌊2 * t * Real.cos θ⌋) :=
    Int.measurable_floor.comp (by fun_prop)
  have hmR : Measurable (fun θ : ℝ => ((⌊2 * t * Real.cos θ⌋ : ℤ) : ℝ)) := by fun_prop
  have hf : Measurable (fun θ : ℝ => Int.fract (2 * t * Real.cos θ)) := by
    unfold Int.fract
    fun_prop
  unfold roundedPotentialTerm roundedLogDistance
  fun_prop

theorem intervalIntegrable_continuousLogTerm (t : ℝ) (i : ℤ) :
    IntervalIntegrable (continuousLogTerm t i) volume 0 Real.pi := by
  unfold continuousLogTerm
  exact intervalIntegrable_log_affine_cos _ _ _ _

theorem intervalIntegrable_roundedPotentialTerm {t : ℝ} (ht : 0 < t) (i : ℤ) :
    IntervalIntegrable (roundedPotentialTerm t i) volume 0 Real.pi := by
  have hscale := one_le_roundingLogScale ht i
  have hconst : IntervalIntegrable (fun _ : ℝ => Real.log (roundingLogScale t i))
      volume 0 Real.pi := intervalIntegrable_const
  apply hconst.mono_fun (measurable_roundedPotentialTerm t i).aestronglyMeasurable
  filter_upwards [] with θ
  simp only [Real.norm_eq_abs, abs_of_nonneg (roundedPotentialTerm_nonneg t i θ),
    abs_of_nonneg (Real.log_nonneg hscale)]
  exact roundedPotentialTerm_le_log_scale ht i θ

theorem nearRoundedTerm_nonneg (t : ℝ) (i : ℤ) (θ : ℝ) :
    0 ≤ nearRoundedTerm t i θ := by
  unfold nearRoundedTerm
  split_ifs
  · exact roundedPotentialTerm_nonneg _ _ _
  · exact le_rfl

theorem intervalIntegrable_nearRoundedTerm {t : ℝ} (ht : 0 < t) (i : ℤ) :
    IntervalIntegrable (nearRoundedTerm t i) volume 0 Real.pi := by
  have hscale := one_le_roundingLogScale ht i
  have hconst : IntervalIntegrable (fun _ : ℝ => Real.log (roundingLogScale t i))
      volume 0 Real.pi := intervalIntegrable_const
  have hm : Measurable (nearRoundedTerm t i) := by
    have hm0 := measurable_roundedPotentialTerm t i
    unfold nearRoundedTerm
    exact Measurable.ite (by measurability) hm0 measurable_const
  apply hconst.mono_fun hm.aestronglyMeasurable
  filter_upwards [] with θ
  have hθ : nearRoundedTerm t i θ ≤ Real.log (roundingLogScale t i) := by
    unfold nearRoundedTerm
    split_ifs
    · exact roundedPotentialTerm_le_log_scale ht i θ
    · exact Real.log_nonneg hscale
  simpa only [Real.norm_eq_abs, abs_of_nonneg (nearRoundedTerm_nonneg t i θ),
    abs_of_nonneg (Real.log_nonneg hscale)] using hθ

theorem measurable_continuousLogTerm (t : ℝ) (i : ℤ) :
    Measurable (continuousLogTerm t i) := by
  unfold continuousLogTerm
  fun_prop

theorem measurable_nearSignedLogTerm (t : ℝ) (i : ℤ) :
    Measurable (nearSignedLogTerm t i) := by
  have hm := measurable_continuousLogTerm t i
  unfold nearSignedLogTerm
  exact Measurable.ite (by measurability) hm measurable_const

theorem intervalIntegrable_nearSignedLogTerm (t : ℝ) (i : ℤ) :
    IntervalIntegrable (nearSignedLogTerm t i) volume 0 Real.pi := by
  apply (intervalIntegrable_continuousLogTerm t i).abs.mono_fun
    (measurable_nearSignedLogTerm t i).aestronglyMeasurable
  filter_upwards [] with θ
  by_cases h : |(i : ℝ) - 2 * t * Real.cos θ| ≤ 2 <;>
    simp [nearSignedLogTerm, continuousLogTerm, h]

theorem measurable_nearLogTerm (t : ℝ) (i : ℤ) :
    Measurable (nearLogTerm t i) := by
  unfold nearLogTerm nearWindowLog
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

theorem intervalIntegrable_nearLogTerm (t : ℝ) (i : ℤ) :
    IntervalIntegrable (nearLogTerm t i) volume 0 Real.pi := by
  apply (intervalIntegrable_continuousLogTerm t i).abs.mono_fun
    (measurable_nearLogTerm t i).aestronglyMeasurable
  filter_upwards [] with θ
  by_cases h : |(i : ℝ) - 2 * t * Real.cos θ| ≤ 2 <;>
    simp [nearLogTerm, nearWindowLog, continuousLogTerm, Real.log_abs, h]

theorem intervalIntegrable_fullRoundingError {t : ℝ} (ht : 0 < t) (i : ℤ) :
    IntervalIntegrable (fullRoundingError t i) volume 0 Real.pi :=
  (intervalIntegrable_roundedPotentialTerm ht i).sub (intervalIntegrable_continuousLogTerm t i)

theorem abs_farRoundingError_le (t : ℝ) (i : ℤ) (θ : ℝ) :
    |farRoundingError t i θ| ≤ farRoundingMajorant t i θ := by
  by_cases h : 2 < |(i : ℝ) - 2 * t * Real.cos θ|
  · simp only [farRoundingError, farRoundingMajorant, h, ↓reduceIte]
    exact abs_roundedLogDistance_sub_log_le_two_div_sq h
  · simp [farRoundingError, farRoundingMajorant, h]

theorem measurable_farRoundingError (t : ℝ) (i : ℤ) :
    Measurable (farRoundingError t i) := by
  have hr := measurable_roundedPotentialTerm t i
  have hc := measurable_continuousLogTerm t i
  unfold farRoundingError
  exact Measurable.ite (by measurability) (hr.sub hc) measurable_const

theorem intervalIntegrable_farRoundingError {t : ℝ} (ht : 0 < t) (i : ℤ) :
    IntervalIntegrable (farRoundingError t i) volume 0 Real.pi := by
  have hscale := one_le_roundingLogScale ht i
  have hconst : IntervalIntegrable (fun _ : ℝ => Real.log (roundingLogScale t i))
      volume 0 Real.pi := intervalIntegrable_const
  apply hconst.mono_fun (measurable_farRoundingError t i).aestronglyMeasurable
  filter_upwards [] with θ
  have hθ : |farRoundingError t i θ| ≤ Real.log (roundingLogScale t i) := by
    by_cases h : 2 < |(i : ℝ) - 2 * t * Real.cos θ|
    · have hr0 := roundedPotentialTerm_nonneg t i θ
      have hr1 := roundedPotentialTerm_le_log_scale ht i θ
      have hc0 : 0 ≤ continuousLogTerm t i θ := by
        apply Real.log_nonneg
        linarith
      have hc1 := continuousLogTerm_le_log_scale ht i θ
      simp only [farRoundingError, h, ↓reduceIte]
      rw [abs_le]
      constructor <;> linarith
    · simp [farRoundingError, h, Real.log_nonneg hscale]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hscale)] using hθ

theorem measurable_farRoundingMajorant (t : ℝ) (i : ℤ) :
    Measurable (farRoundingMajorant t i) := by
  unfold farRoundingMajorant
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

theorem farRoundingMajorant_nonneg (t : ℝ) (i : ℤ) (θ : ℝ) :
    0 ≤ farRoundingMajorant t i θ := by
  unfold farRoundingMajorant
  split_ifs <;> positivity

theorem intervalIntegrable_farRoundingMajorant (t : ℝ) (i : ℤ) :
    IntervalIntegrable (farRoundingMajorant t i) volume 0 Real.pi := by
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 Real.pi :=
    intervalIntegrable_const
  apply hconst.mono_fun (measurable_farRoundingMajorant t i).aestronglyMeasurable
  filter_upwards [] with θ
  have hθ : farRoundingMajorant t i θ ≤ 1 := by
    by_cases h : 2 < |(i : ℝ) - 2 * t * Real.cos θ|
    · have hsq : 4 < ((i : ℝ) - 2 * t * Real.cos θ) ^ 2 := by
        nlinarith [sq_abs ((i : ℝ) - 2 * t * Real.cos θ)]
      have hnz : ((i : ℝ) - 2 * t * Real.cos θ) ^ 2 ≠ 0 := by linarith
      simp only [farRoundingMajorant, h, ↓reduceIte]
      apply (div_le_one (by linarith : 0 < ((i : ℝ) - 2 * t * Real.cos θ) ^ 2)).2
      linarith
    · simp [farRoundingMajorant, h]
  simp only [Real.norm_eq_abs, abs_of_nonneg (farRoundingMajorant_nonneg t i θ), abs_one]
  exact hθ

theorem fullRoundingError_eq_far_add_near_sub (t : ℝ) (i : ℤ) (θ : ℝ) :
    fullRoundingError t i θ = farRoundingError t i θ + nearRoundedTerm t i θ -
      nearSignedLogTerm t i θ := by
  by_cases h : 2 < |(i : ℝ) - 2 * t * Real.cos θ|
  · have hn : ¬|(i : ℝ) - 2 * t * Real.cos θ| ≤ 2 := not_le.mpr h
    simp [fullRoundingError, farRoundingError, nearRoundedTerm, nearSignedLogTerm, h, hn]
  · have hn : |(i : ℝ) - 2 * t * Real.cos θ| ≤ 2 := le_of_not_gt h
    simp [fullRoundingError, farRoundingError, nearRoundedTerm, nearSignedLogTerm, h, hn]

theorem abs_nearSignedLogTerm_eq_nearLogTerm (t : ℝ) (i : ℤ) (θ : ℝ) :
    |nearSignedLogTerm t i θ| = nearLogTerm t i θ := by
  by_cases h : |(i : ℝ) - 2 * t * Real.cos θ| ≤ 2 <;>
    simp [nearSignedLogTerm, nearLogTerm, nearWindowLog, continuousLogTerm, Real.log_abs, h]

end LargestTypicalDegrees
