/- Uniform estimates for the endpoint part of the arcsine near field. -/
import NearFieldBulk

open scoped BigOperators Topology Real
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- Monotonicity in the endpoints for a nonnegative interval integrand. -/
theorem intervalIntegral_le_of_subset_of_nonneg {f : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (ha : a ∈ Set.Icc c d) (hb : b ∈ Set.Icc c d)
    (hf : IntervalIntegrable f volume c d) (hf0 : ∀ x ∈ Set.Icc c d, 0 ≤ f x) :
    (∫ x in a..b, f x) ≤ ∫ x in c..d, f x := by
  have hcd : c ≤ d := ha.1.trans (hab.trans hb.2)
  have haU : a ∈ Set.uIcc c d := by simpa only [Set.uIcc_of_le hcd] using ha
  have hbU : b ∈ Set.uIcc c d := by simpa only [Set.uIcc_of_le hcd] using hb
  have hca : c ≤ a := ha.1
  have hbd : b ≤ d := hb.2
  have hcaI : IntervalIntegrable f volume c a :=
    hf.mono (Set.uIcc_subset_uIcc_left haU) le_rfl
  have habI : IntervalIntegrable f volume a b :=
    hf.mono (Set.uIcc_subset_uIcc haU hbU) le_rfl
  have hbdI : IntervalIntegrable f volume b d :=
    hf.mono (Set.uIcc_subset_uIcc_right hbU) le_rfl
  have hca0 : 0 ≤ ∫ x in c..a, f x := by
    apply intervalIntegral.integral_nonneg hca
    intro x hx
    exact hf0 x ⟨hx.1, hx.2.trans (hab.trans hbd)⟩
  have hbd0 : 0 ≤ ∫ x in b..d, f x := by
    apply intervalIntegral.integral_nonneg hbd
    intro x hx
    exact hf0 x ⟨hca.trans (hab.trans hx.1), hx.2⟩
  have h₁ := intervalIntegral.integral_add_adjacent_intervals hcaI habI
  have h₂ := intervalIntegral.integral_add_adjacent_intervals habI hbdI
  have h₃ := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono (Set.uIcc_subset_uIcc_left hbU) le_rfl) hbdI
  linarith

/-- The endpoint majorant in the distance `u = 2t - |y|`. -/
noncomputable def endpointSingular (u : ℝ) : ℝ :=
  (2 * |Real.log u| + Real.log 2) / √u

theorem endpointSingular_nonneg (u : ℝ) : 0 ≤ endpointSingular u := by
  unfold endpointSingular
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  positivity

theorem intervalIntegrable_endpointSingular :
    IntervalIntegrable endpointSingular volume 0 5 := by
  have hlog : IntervalIntegrable (fun u => |Real.log u| / √u) volume 0 5 :=
    intervalIntegrable_abs_log_div_sqrt (by norm_num) (by norm_num)
  have hroot : IntervalIntegrable (fun u => 1 / √u) volume 0 5 := by
    apply (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 / 2))).congr
    intro u hu
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 5)] at hu
    dsimp only
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hu.1.le]
    exact (one_div _).symm
  have h := (hlog.const_mul 2).add (hroot.const_mul (Real.log 2))
  apply h.congr
  intro u hu
  dsimp [endpointSingular]
  ring_nf

/-- A crude but completely explicit mass bound for the endpoint majorant. -/
theorem integral_endpointSingular_le :
    (∫ u in 0..5, endpointSingular u) ≤
      256 * (5 : ℝ) ^ (1 / 4 : ℝ) + 2 * Real.log 2 * √5 := by
  have hlog : IntervalIntegrable (fun u => |Real.log u| / √u) volume 0 5 :=
    intervalIntegrable_abs_log_div_sqrt (by norm_num) (by norm_num)
  have hroot : IntervalIntegrable (fun u => 1 / √u) volume 0 5 := by
    apply (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 / 2))).congr
    intro u hu
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 5)] at hu
    dsimp only
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hu.1.le]
    exact (one_div _).symm
  have hrootInt : (∫ u in 0..5, 1 / √u) = 2 * √5 := by
    calc
      _ = ∫ u in 0..5, u ^ (-(1 / 2) : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 5)] at hu
        dsimp only
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hu.1]
        exact one_div _
      _ = (5 ^ (-(1 / 2) + 1) - 0 ^ (-(1 / 2) + 1)) / (-(1 / 2) + 1) :=
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))
      _ = 2 * √5 := by
        norm_num [Real.zero_rpow, ← Real.sqrt_eq_rpow]
        ring_nf
  have hdecomp : endpointSingular = fun u =>
      2 * (|Real.log u| / √u) + Real.log 2 * (1 / √u) := by
    funext u
    dsimp [endpointSingular]
    ring_nf
  rw [hdecomp, intervalIntegral.integral_add (hlog.const_mul 2)
    (hroot.const_mul (Real.log 2)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hrootInt]
  have hlogBound := integral_abs_log_div_sqrt_le (B := 5) (by norm_num) (by norm_num)
  linarith


/-- The explicit upper bound on the endpoint-singular mass. -/
noncomputable def endpointSingularMass : ℝ :=
  256 * (5 : ℝ) ^ (1 / 4 : ℝ) + 2 * Real.log 2 * √5

theorem integral_endpointSingular_le_mass :
    (∫ u in 0..5, endpointSingular u) ≤ endpointSingularMass :=
  integral_endpointSingular_le

/-- Positive branch of the folded endpoint substitution. -/
theorem endpointSingular_branch_pos {t a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbound : ∀ y ∈ Set.Icc a b, 0 ≤ 2 * t - |y| ∧ 2 * t - |y| ≤ 5) :
    IntervalIntegrable (fun y => endpointSingular (2 * t - |y|)) volume a b ∧
      (∫ y in a..b, endpointSingular (2 * t - |y|)) ≤ endpointSingularMass := by
  let c := 2 * t - b
  let d := 2 * t - a
  have hb' := hbound b ⟨hab, le_rfl⟩
  have ha' := hbound a ⟨le_rfl, hab⟩
  rw [abs_of_nonneg (ha.trans hab)] at hb'
  rw [abs_of_nonneg ha] at ha'
  have hc : c ∈ Set.Icc (0 : ℝ) 5 := ⟨hb'.1, hb'.2⟩
  have hd : d ∈ Set.Icc (0 : ℝ) 5 := ⟨ha'.1, ha'.2⟩
  have hcd : c ≤ d := by dsimp [c, d]; linarith
  have hcU : c ∈ Set.uIcc (0 : ℝ) 5 := by
    simpa only [Set.uIcc_of_le (hc.1.trans (hcd.trans hd.2))] using hc
  have hdU : d ∈ Set.uIcc (0 : ℝ) 5 := by
    simpa only [Set.uIcc_of_le (hc.1.trans (hcd.trans hd.2))] using hd
  have hsub : IntervalIntegrable endpointSingular volume c d :=
    intervalIntegrable_endpointSingular.mono (Set.uIcc_subset_uIcc hcU hdU) le_rfl
  have hI0 : IntervalIntegrable (fun y => endpointSingular (2 * t - y)) volume a b := by
    have hcomp := (hsub.comp_sub_left (2 * t)).symm
    dsimp [c, d] at hcomp
    convert hcomp using 1 <;> ring_nf
  have hI : IntervalIntegrable (fun y => endpointSingular (2 * t - |y|)) volume a b := by
    apply hI0.congr
    intro y hy
    rw [Set.uIoc_of_le hab] at hy
    dsimp only
    rw [abs_of_nonneg (ha.trans hy.1.le)]
  refine ⟨hI, ?_⟩
  calc
    (∫ y in a..b, endpointSingular (2 * t - |y|)) =
        ∫ y in a..b, endpointSingular (2 * t - y) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      dsimp only
      rw [abs_of_nonneg (ha.trans hy.1)]
    _ = ∫ u in c..d, endpointSingular u := by
      simpa only [c, d] using
        (intervalIntegral.integral_comp_sub_left (a := a) (b := b) endpointSingular (2 * t))
    _ ≤ ∫ u in 0..5, endpointSingular u :=
      intervalIntegral_le_of_subset_of_nonneg hcd hc hd intervalIntegrable_endpointSingular
        (fun u hu => endpointSingular_nonneg u)
    _ ≤ endpointSingularMass := integral_endpointSingular_le_mass


/-- Negative branch of the folded endpoint substitution. -/
theorem endpointSingular_branch_neg {t a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0)
    (hbound : ∀ y ∈ Set.Icc a b, 0 ≤ 2 * t - |y| ∧ 2 * t - |y| ≤ 5) :
    IntervalIntegrable (fun y => endpointSingular (2 * t - |y|)) volume a b ∧
      (∫ y in a..b, endpointSingular (2 * t - |y|)) ≤ endpointSingularMass := by
  let c := 2 * t + a
  let d := 2 * t + b
  have ha' := hbound a ⟨le_rfl, hab⟩
  have hb' := hbound b ⟨hab, le_rfl⟩
  rw [abs_of_nonpos (hab.trans hb)] at ha'
  rw [abs_of_nonpos hb] at hb'
  have hc : c ∈ Set.Icc (0 : ℝ) 5 := by
    dsimp [c]
    constructor <;> linarith [ha'.1, ha'.2]
  have hd : d ∈ Set.Icc (0 : ℝ) 5 := by
    dsimp [d]
    constructor <;> linarith [hb'.1, hb'.2]
  have hcd : c ≤ d := by dsimp [c, d]; linarith
  have h05 : (0 : ℝ) ≤ 5 := hc.1.trans (hcd.trans hd.2)
  have hcU : c ∈ Set.uIcc (0 : ℝ) 5 := by
    simpa only [Set.uIcc_of_le h05] using hc
  have hdU : d ∈ Set.uIcc (0 : ℝ) 5 := by
    simpa only [Set.uIcc_of_le h05] using hd
  have hsub : IntervalIntegrable endpointSingular volume c d :=
    intervalIntegrable_endpointSingular.mono (Set.uIcc_subset_uIcc hcU hdU) le_rfl
  have hI0 : IntervalIntegrable (fun y => endpointSingular (2 * t + y)) volume a b := by
    have hcomp := hsub.comp_add_right (2 * t)
    dsimp [c, d] at hcomp
    convert hcomp using 1 <;> ring_nf
  have hI : IntervalIntegrable (fun y => endpointSingular (2 * t - |y|)) volume a b := by
    apply hI0.congr
    intro y hy
    rw [Set.uIoc_of_le hab] at hy
    dsimp only
    rw [abs_of_nonpos (hy.2.trans hb)]
    congr 2
    ring_nf
  refine ⟨hI, ?_⟩
  calc
    (∫ y in a..b, endpointSingular (2 * t - |y|)) =
        ∫ y in a..b, endpointSingular (2 * t + y) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      dsimp only
      rw [abs_of_nonpos (hy.2.trans hb)]
      congr 2
      ring_nf
    _ = ∫ u in c..d, endpointSingular u := by
      simpa only [c, d] using
        (intervalIntegral.integral_comp_add_left (a := a) (b := b) endpointSingular (2 * t))
    _ ≤ ∫ u in 0..5, endpointSingular u :=
      intervalIntegral_le_of_subset_of_nonneg hcd hc hd intervalIntegrable_endpointSingular
        (fun u hu => endpointSingular_nonneg u)
    _ ≤ endpointSingularMass := integral_endpointSingular_le_mass

/-- Both branches together: crossing zero costs only a factor of two. -/
theorem integral_endpointSingular_abs_le_two_mass {t a b : ℝ} (hab : a ≤ b)
    (hbound : ∀ y ∈ Set.Icc a b, 0 ≤ 2 * t - |y| ∧ 2 * t - |y| ≤ 5) :
    IntervalIntegrable (fun y => endpointSingular (2 * t - |y|)) volume a b ∧
      (∫ y in a..b, endpointSingular (2 * t - |y|)) ≤ 2 * endpointSingularMass := by
  by_cases ha : 0 ≤ a
  · have h := endpointSingular_branch_pos ha hab hbound
    exact ⟨h.1, h.2.trans (by
      have hm : 0 ≤ endpointSingularMass := by
        dsimp [endpointSingularMass]
        positivity
      linarith)⟩
  by_cases hb : b ≤ 0
  · have h := endpointSingular_branch_neg hab hb hbound
    exact ⟨h.1, h.2.trans (by
      have hm : 0 ≤ endpointSingularMass := by
        dsimp [endpointSingularMass]
        positivity
      linarith)⟩
  · have ha0 : a ≤ 0 := le_of_not_ge ha
    have hb0 : 0 ≤ b := le_of_not_ge hb
    have hneg := endpointSingular_branch_neg (b := 0) ha0 le_rfl (by
      intro y hy
      exact hbound y ⟨hy.1, hy.2.trans hb0⟩)
    have hpos := endpointSingular_branch_pos (a := 0) le_rfl hb0 (by
      intro y hy
      exact hbound y ⟨ha0.trans hy.1, hy.2⟩)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hneg.1 hpos.1
    refine ⟨hneg.1.trans hpos.1, ?_⟩
    rw [← hadd]
    calc
      _ ≤ endpointSingularMass + endpointSingularMass := add_le_add hneg.2 hpos.2
      _ = 2 * endpointSingularMass := by ring_nf


/-- The endpoint density bound, before applying the two-scale inequality. -/
theorem scaledArcsineDensity_le_sqrt_distance {t y : ℝ} (ht : 0 < t)
    (hu : 0 < 2 * t - |y|) :
    scaledArcsineDensity t y ≤ (√(2 * t))⁻¹ * (√(2 * t - |y|))⁻¹ := by
  have hv : 0 < 2 * t + |y| := by positivity
  have hfactor : 4 * t ^ 2 - y ^ 2 = (2 * t - |y|) * (2 * t + |y|) := by
    rw [← sq_abs y]
    ring_nf
  have hvT : √(2 * t + |y|) ≥ √(2 * t) :=
    Real.sqrt_le_sqrt (by linarith [abs_nonneg y])
  have huInv : (√(2 * t - |y|))⁻¹ ≤ (√(2 * t - |y|))⁻¹ := le_rfl
  have hvInv : (√(2 * t + |y|))⁻¹ ≤ (√(2 * t))⁻¹ :=
    (inv_le_inv₀ (Real.sqrt_pos.2 hv) (Real.sqrt_pos.2 (by positivity : 0 < 2 * t))).2 hvT
  rw [scaledArcsineDensity_def, Real.sqrt_inv, hfactor, Real.sqrt_mul hu.le, mul_inv,
    mul_comm ((√(2 * t))⁻¹) ((√(2 * t - |y|))⁻¹)]
  exact mul_le_mul huInv hvInv (by positivity) (by positivity)

/-- Integrability of `|log|s|| / √|s|` on the symmetric window. -/
theorem intervalIntegrable_abs_log_div_sqrt_abs_neg_two_two :
    IntervalIntegrable (fun s => |Real.log s| / √|s|) volume (-2) 2 := by
  have hp0 : IntervalIntegrable (fun s => |Real.log s| / √s) volume 0 2 :=
    intervalIntegrable_abs_log_div_sqrt (by norm_num) (by norm_num)
  have hp : IntervalIntegrable (fun s => |Real.log s| / √|s|) volume 0 2 := by
    apply hp0.congr
    intro s hs
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hs
    dsimp only
    rw [abs_of_nonneg hs.1.le]
  have hn : IntervalIntegrable (fun s => |Real.log s| / √|s|) volume (-2) 0 := by
    have hn0 := (hp.comp_sub_left 0).symm
    norm_num at hn0
    apply hn0.congr
    intro s hs
    dsimp only
  exact hn.trans hp

/-- Translation of the symmetric singular integrable function. -/
theorem intervalIntegrable_nearWindowLog_div_sqrt (i : ℝ) :
    IntervalIntegrable (fun y => nearWindowLog i y / √|i - y|)
      volume (i - 2) (i + 2) := by
  have h := intervalIntegrable_abs_log_div_sqrt_abs_neg_two_two
  change IntervalIntegrable (fun y => |Real.log (i - y)| / √|i - y|)
    volume (i - 2) (i + 2)
  convert (h.comp_sub_left i).symm using 1
  ring_nf

/-- The symmetric singular mass, with a nonoptimized explicit bound. -/
theorem integral_abs_log_div_sqrt_abs_neg_two_two_le :
    (∫ s in -2..2, |Real.log s| / √|s|) ≤ 256 * (2 : ℝ) ^ (1 / 4 : ℝ) := by
  have hleft := intervalIntegrable_abs_log_div_sqrt_abs_neg_two_two.mono
    (Set.uIcc_subset_uIcc_left (x := (0 : ℝ)) (by norm_num)) le_rfl
  have hright := intervalIntegrable_abs_log_div_sqrt_abs_neg_two_two.mono
    (Set.uIcc_subset_uIcc_right (x := (0 : ℝ)) (by norm_num)) le_rfl
  have hneg : (∫ s in -2..0, |Real.log s| / √|s|) =
      ∫ s in 0..2, |Real.log s| / √s := by
    calc
      _ = ∫ s in -2..0, |Real.log (-s)| / √|-s| := by
        apply intervalIntegral.integral_congr
        intro s hs
        simp [Real.log_neg_eq_log, abs_neg]
      _ = ∫ s in 0..2, |Real.log s| / √|s| := by
        simpa using (intervalIntegral.integral_comp_neg
          (a := -2) (b := 0) (fun s => |Real.log s| / √|s|))
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hs
        dsimp only
        rw [abs_of_nonneg hs.1]
  have hpos : (∫ s in 0..2, |Real.log s| / √|s|) = ∫ s in 0..2, |Real.log s| / √s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hs
    dsimp only
    rw [abs_of_nonneg hs.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hneg, hpos]
  have hp : (∫ s in 0..2, |Real.log s| / √s) ≤ 128 * (2 : ℝ) ^ (1 / 4 : ℝ) :=
    integral_abs_log_div_sqrt_le (by norm_num) (by norm_num)
  have hnonneg : 0 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
  linarith

/-- Translated form of the symmetric singular-mass bound. -/
theorem integral_nearWindowLog_div_sqrt_le (i : ℝ) :
    (∫ y in i - 2..i + 2, nearWindowLog i y / √|i - y|) ≤
      256 * (2 : ℝ) ^ (1 / 4 : ℝ) := by
  have h := intervalIntegral.integral_comp_sub_left
    (a := i - 2) (b := i + 2) (fun s => |Real.log s| / √|s|) i
  calc
    _ = ∫ s in i - (i + 2)..i - (i - 2), |Real.log s| / √|s| := by
      simpa only [nearWindowLog] using h
    _ = ∫ s in -2..2, |Real.log s| / √|s| := by congr 2 <;> ring_nf
    _ ≤ _ := integral_abs_log_div_sqrt_abs_neg_two_two_le


/-- Pointwise two-scale estimate away from the two singular sites. -/
theorem nearWindowLog_mul_density_le_endpoint_of_pos {t i y : ℝ} (ht : 0 < t)
    (hu : 0 < 2 * t - |y|) (hr : 0 < |i - y|) (hr2 : |i - y| ≤ 2) :
    nearWindowLog i y * scaledArcsineDensity t y ≤
      (√(2 * t))⁻¹ * (endpointSingular (2 * t - |y|) + nearWindowLog i y / √|i - y|) := by
  have hlogeq : nearWindowLog i y = |Real.log (|i - y|)| := by
    simp only [nearWindowLog, Real.log_abs]
  calc
    _ = |Real.log (|i - y|)| * scaledArcsineDensity t y := by rw [hlogeq]
    _ ≤ |Real.log (|i - y|)| * ((√(2 * t))⁻¹ * (√(2 * t - |y|))⁻¹) :=
      mul_le_mul_of_nonneg_left (scaledArcsineDensity_le_sqrt_distance ht hu) (abs_nonneg _)
    _ = (√(2 * t))⁻¹ * (|Real.log (|i - y|)| / √(2 * t - |y|)) := by
      rw [div_eq_mul_inv]
      ring_nf
    _ ≤ (√(2 * t))⁻¹ *
        (endpointSingular (2 * t - |y|) + |Real.log (|i - y|)| / √|i - y|) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
      simpa only [endpointSingular] using abs_log_div_sqrt_le_two_scale hu hr hr2
    _ = _ := by rw [hlogeq]

/-- The same estimate at every point, with the zero-distance conventions
handled explicitly. -/
theorem nearWindowLog_mul_density_le_endpoint {t i y : ℝ} (ht : 0 < t)
    (hu : 0 ≤ 2 * t - |y|) (hr2 : |i - y| ≤ 2) :
    nearWindowLog i y * scaledArcsineDensity t y ≤
      (√(2 * t))⁻¹ * (endpointSingular (2 * t - |y|) + nearWindowLog i y / √|i - y|) := by
  by_cases hu0 : 2 * t - |y| = 0
  · have hfactor : 4 * t ^ 2 - y ^ 2 = (2 * t - |y|) * (2 * t + |y|) := by
      rw [← sq_abs y]
      ring_nf
    have hd : scaledArcsineDensity t y = 0 := by
      rw [scaledArcsineDensity_def, Real.sqrt_inv, hfactor, hu0]
      simp
    rw [hd, mul_zero]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (add_nonneg (endpointSingular_nonneg _) (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))
  · by_cases hr0 : |i - y| = 0
    · have hiy : i - y = 0 := abs_eq_zero.mp hr0
      have hn : nearWindowLog i y = 0 := by simp [nearWindowLog, hiy]
      rw [hn, zero_mul, zero_div, add_zero]
      exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (endpointSingular_nonneg _)
    · exact nearWindowLog_mul_density_le_endpoint_of_pos ht
        (lt_of_le_of_ne hu (Ne.symm hu0))
        (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hr0)) hr2

/-- Fully explicit and zero-crossing-safe endpoint near-window estimate. -/
theorem integral_nearWindowLog_mul_density_le_endpoint {t i : ℝ} (ht : 0 < t)
    (hbound : ∀ y ∈ Set.Icc (i - 2) (i + 2),
      0 ≤ 2 * t - |y| ∧ 2 * t - |y| ≤ 5) :
    (∫ y in i - 2..i + 2, nearWindowLog i y * scaledArcsineDensity t y) ≤
      (√(2 * t))⁻¹ * (2 * endpointSingularMass + 256 * (2 : ℝ) ^ (1 / 4 : ℝ)) := by
  have hab : i - 2 ≤ i + 2 := by linarith
  have hfold := integral_endpointSingular_abs_le_two_mass (t := t) hab hbound
  have hsecond := intervalIntegrable_nearWindowLog_div_sqrt i
  have hsum : IntervalIntegrable (fun y =>
      endpointSingular (2 * t - |y|) + nearWindowLog i y / √|i - y|)
      volume (i - 2) (i + 2) := hfold.1.add hsecond
  have hmaj : IntervalIntegrable (fun y => (√(2 * t))⁻¹ *
      (endpointSingular (2 * t - |y|) + nearWindowLog i y / √|i - y|))
      volume (i - 2) (i + 2) := hsum.const_mul _
  have hprod : IntervalIntegrable
      (fun y => nearWindowLog i y * scaledArcsineDensity t y)
      volume (i - 2) (i + 2) := by
    apply hmaj.mono_fun
    · apply Measurable.aestronglyMeasurable
      dsimp [nearWindowLog, scaledArcsineDensity]
      fun_prop
    · filter_upwards [self_mem_ae_restrict measurableSet_uIoc] with y hy
      have hy' : y ∈ Set.Icc (i - 2) (i + 2) := by
        have hy'' : y ∈ Set.Ioc (i - 2) (i + 2) := by
          simpa only [Set.uIoc_of_le hab] using hy
        exact Set.Ioc_subset_Icc_self hy''
      have hyDist : |i - y| ≤ 2 := by
        apply abs_le.mpr
        constructor <;> linarith [hy'.1, hy'.2]
      have hL : 0 ≤ nearWindowLog i y * scaledArcsineDensity t y :=
        mul_nonneg (abs_nonneg _) (by simp [scaledArcsineDensity])
      have hR : 0 ≤ (√(2 * t))⁻¹ *
          (endpointSingular (2 * t - |y|) + nearWindowLog i y / √|i - y|) :=
        mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (add_nonneg (endpointSingular_nonneg _)
            (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))
      simp only [Real.norm_eq_abs, abs_of_nonneg hL, abs_of_nonneg hR]
      exact nearWindowLog_mul_density_le_endpoint ht (hbound y hy').1 hyDist
  calc
    _ ≤ ∫ y in i - 2..i + 2, (√(2 * t))⁻¹ *
        (endpointSingular (2 * t - |y|) + nearWindowLog i y / √|i - y|) := by
      apply intervalIntegral.integral_mono_on hab hprod hmaj
      intro y hy
      have hyDist : |i - y| ≤ 2 := by
        apply abs_le.mpr
        constructor <;> linarith [hy.1, hy.2]
      exact nearWindowLog_mul_density_le_endpoint ht (hbound y hy).1 hyDist
    _ = (√(2 * t))⁻¹ *
        ((∫ y in i - 2..i + 2, endpointSingular (2 * t - |y|)) +
          ∫ y in i - 2..i + 2, nearWindowLog i y / √|i - y|) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hfold.1 hsecond]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left
      · exact add_le_add hfold.2 (integral_nearWindowLog_div_sqrt_le i)
      · exact inv_nonneg.mpr (Real.sqrt_nonneg _)


/-- The scaled density vanishes outside its support, with Mathlib's `sqrt`
and inverse conventions made explicit. -/
theorem scaledArcsineDensity_eq_zero_of_nonpos {t y : ℝ} (ht : 0 < t)
    (hu : 2 * t - |y| ≤ 0) : scaledArcsineDensity t y = 0 := by
  have hfactor : 4 * t ^ 2 - y ^ 2 = (2 * t - |y|) * (2 * t + |y|) := by
    rw [← sq_abs y]
    ring_nf
  rw [scaledArcsineDensity_def, Real.sqrt_inv, hfactor,
    Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hu (by positivity))]
  simp

/-- Range estimates on a support-clipped near-window. -/
theorem endpoint_clipped_range {t i y : ℝ}
    (hi3 : 2 * t - |i| < 3)
    (hy : |i - y| ≤ 2) (hs : 0 ≤ 2 * t - |y|) :
    0 ≤ 2 * t - |y| ∧ 2 * t - |y| ≤ 5 := by
  refine ⟨hs, ?_⟩
  have habs : |i| - |y| ≤ 2 := by
    calc
      |i| - |y| ≤ |i - y| := abs_sub_abs_le_abs_sub i y
      _ ≤ 2 := hy
  linarith

/-- Endpoint estimate on an arbitrary subinterval of the near-window. -/
theorem integral_nearWindowLog_mul_density_le_endpoint_on
    {t i a b : ℝ} (ht : 0 < t) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (i - 2) (i + 2))
    (hbound : ∀ y ∈ Set.Icc a b, 0 ≤ 2 * t - |y| ∧ 2 * t - |y| ≤ 5) :
    (∫ y in a..b, nearWindowLog i y * scaledArcsineDensity t y) ≤
      (√(2 * t))⁻¹ * (2 * endpointSingularMass + 256 * (2 : ℝ) ^ (1 / 4 : ℝ)) := by
  have hfold := integral_endpointSingular_abs_le_two_mass (t := t) hab hbound
  have hsecond := intervalIntegrable_nearWindowLog_div_sqrt i
  have hsecond_ab : IntervalIntegrable (fun y => nearWindowLog i y / √|i - y|)
      volume a b := by
    have ha : a ∈ Set.uIcc (i - 2) (i + 2) := by
      rw [Set.uIcc_of_le (by linarith : i - 2 ≤ i + 2)]
      exact hsub (Set.left_mem_Icc.mpr hab)
    have hb : b ∈ Set.uIcc (i - 2) (i + 2) := by
      rw [Set.uIcc_of_le (by linarith : i - 2 ≤ i + 2)]
      exact hsub (Set.right_mem_Icc.mpr hab)
    exact hsecond.mono (Set.uIcc_subset_uIcc ha hb) le_rfl
  have hsecond_le : (∫ y in a..b, nearWindowLog i y / √|i - y|) ≤
      ∫ y in i - 2..i + 2, nearWindowLog i y / √|i - y| := by
    apply intervalIntegral_le_of_subset_of_nonneg hab
      (hsub (Set.left_mem_Icc.mpr hab)) (hsub (Set.right_mem_Icc.mpr hab)) hsecond
    intro y hy
    exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hsum : IntervalIntegrable (fun y =>
      endpointSingular (2 * t - |y|) + nearWindowLog i y / √|i - y|)
      volume a b := hfold.1.add hsecond_ab
  have hmaj : IntervalIntegrable (fun y => (√(2 * t))⁻¹ *
      (endpointSingular (2 * t - |y|) + nearWindowLog i y / √|i - y|))
      volume a b := hsum.const_mul _
  have hprod : IntervalIntegrable
      (fun y => nearWindowLog i y * scaledArcsineDensity t y) volume a b := by
    apply hmaj.mono_fun
    · apply Measurable.aestronglyMeasurable
      dsimp [nearWindowLog, scaledArcsineDensity]
      fun_prop
    · filter_upwards [self_mem_ae_restrict measurableSet_uIoc] with y hy
      have hy' : y ∈ Set.Icc a b := by
        have hy'' : y ∈ Set.Ioc a b := by simpa only [Set.uIoc_of_le hab] using hy
        exact Set.Ioc_subset_Icc_self hy''
      have hyDist : |i - y| ≤ 2 := by
        have hyN := hsub hy'
        apply abs_le.mpr
        constructor <;> linarith [hyN.1, hyN.2]
      have hL : 0 ≤ nearWindowLog i y * scaledArcsineDensity t y :=
        mul_nonneg (abs_nonneg _) (by simp [scaledArcsineDensity])
      have hR : 0 ≤ (√(2 * t))⁻¹ *
          (endpointSingular (2 * t - |y|) + nearWindowLog i y / √|i - y|) :=
        mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (add_nonneg (endpointSingular_nonneg _)
            (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))
      simp only [Real.norm_eq_abs, abs_of_nonneg hL, abs_of_nonneg hR]
      exact nearWindowLog_mul_density_le_endpoint ht (hbound y hy').1 hyDist
  calc
    _ ≤ ∫ y in a..b, (√(2 * t))⁻¹ *
        (endpointSingular (2 * t - |y|) + nearWindowLog i y / √|i - y|) := by
      apply intervalIntegral.integral_mono_on hab hprod hmaj
      intro y hy
      have hyDist : |i - y| ≤ 2 := by
        have hyN := hsub hy
        apply abs_le.mpr
        constructor <;> linarith [hyN.1, hyN.2]
      exact nearWindowLog_mul_density_le_endpoint ht (hbound y hy).1 hyDist
    _ = (√(2 * t))⁻¹ *
        ((∫ y in a..b, endpointSingular (2 * t - |y|)) +
          ∫ y in a..b, nearWindowLog i y / √|i - y|) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hfold.1 hsecond_ab]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left
      · exact add_le_add hfold.2 (hsecond_le.trans (integral_nearWindowLog_div_sqrt_le i))
      · exact inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- Endpoint estimate on the intersection of the near-window with the
arcsine support. -/
theorem integral_nearWindowLog_mul_density_le_endpoint_clipped
    {t i a b : ℝ} (ht : 0 < t)
    (ha : a = max (i - 2) (-2 * t)) (hb : b = min (i + 2) (2 * t))
    (hab : a ≤ b) (hi3 : 2 * t - |i| < 3) :
    (∫ y in a..b, nearWindowLog i y * scaledArcsineDensity t y) ≤
      (√(2 * t))⁻¹ * (2 * endpointSingularMass + 256 * (2 : ℝ) ^ (1 / 4 : ℝ)) := by
  apply integral_nearWindowLog_mul_density_le_endpoint_on ht hab
  · intro y hy
    have ha' : i - 2 ≤ a := by rw [ha]; exact le_max_left _ _
    have hb' : b ≤ i + 2 := by rw [hb]; exact min_le_left _ _
    exact ⟨ha'.trans hy.1, hy.2.trans hb'⟩
  intro y hy
  have hya : i - 2 ≤ y := by
    have ha' : i - 2 ≤ a := by rw [ha]; exact le_max_left _ _
    exact ha'.trans hy.1
  have hyb : y ≤ i + 2 := by
    have hb' : b ≤ i + 2 := by rw [hb]; exact min_le_left _ _
    exact hy.2.trans hb'
  have hyDist : |i - y| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hyneg : -2 * t ≤ y := by
    have ha' : -2 * t ≤ a := by rw [ha]; exact le_max_right _ _
    exact ha'.trans hy.1
  have hypos : y ≤ 2 * t := by
    have hb' : b ≤ 2 * t := by rw [hb]; exact min_le_right _ _
    exact hy.2.trans hb'
  have hs : 0 ≤ 2 * t - |y| := by
    have habs : |y| ≤ 2 * t := abs_le.mpr ⟨by nlinarith [hyneg], hypos⟩
    linarith
  exact endpoint_clipped_range hi3 hyDist hs



end LargestTypicalDegrees
