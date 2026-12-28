import CentralPositionRiemann
import IntervalResidualEnergy

/-!
# Residual energy controls the central two-value bad count

This module proves the deterministic part of Step 3 of crystallization.  The
reference mean is the actual integrated smoothed-arcsine mean; no residual
energy bound is asserted here.  A mean error smaller than the integer margin
preserves both adjacent integers, and every remaining bad window contributes
at least two to the nonnegative integer residual.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise Real Nat BoundedContinuousFunction

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

/-- Integer residual energy on the shifted windows used by the central
bad-window event. -/
noncomputable def centralResidualEnergy (R : ℕ) (r : ℤ) (h : ℕ)
    (η : ℤ → ℤ) (ρ : ℤ → ℝ) : ℝ :=
  ∑ a ∈ centralSample R, roundingResidual (integerWindowCount η (a + r) h)
    (referenceWindowMean ρ (a + r) h)

lemma centralResidualEnergy_nonneg (R : ℕ) (r : ℤ) (h : ℕ)
    (η : ℤ → ℤ) (ρ : ℤ → ℝ) : 0 ≤ centralResidualEnergy R r h η ρ := by
  apply Finset.sum_nonneg
  intro a ha
  exact roundingResidual_nonneg _ _

/-- The window in a translated configuration is the corresponding shifted
integer window. -/
lemma integerWindowCount_translateConfiguration (η : ℤ → ℤ) (a r : ℤ) (h : ℕ) :
    integerWindowCount η (a + r) h =
      ∑ i ∈ Finset.Ico r (r + (h : ℤ)), translateConfiguration a η i := by
  unfold integerWindowCount translateConfiguration
  have hsum := Finset.sum_Ico_add η r (r + (h : ℤ)) a
  simpa only [add_assoc, add_comm, add_left_comm] using hsum.symm

/-- If `q` is separated from the integers by more than `δ`, then any `m`
within `δ` of `q` has the same floor and ceiling. -/
lemma floor_ceil_eq_of_integerDist {m q δ : ℝ} (hδ : 0 < δ)
    (hdist : δ < integerDist q) (hmq : |m - q| < δ) :
    ⌊m⌋ = ⌊q⌋ ∧ ⌈m⌉ = ⌈q⌉ := by
  let k : ℤ := ⌊q⌋
  have hqfloor : (k : ℝ) ≤ q := Int.floor_le q
  have hqceil : q < (k : ℝ) + 1 := Int.lt_floor_add_one q
  have hdk : δ < |q - (k : ℝ)| := hdist.trans_le (round_le q k)
  have hdk1 : δ < |q - ((k + 1 : ℤ) : ℝ)| := hdist.trans_le (round_le q (k + 1))
  have hqk : δ < q - (k : ℝ) := by
    rwa [abs_of_nonneg (sub_nonneg.mpr hqfloor)] at hdk
  have hqk1 : δ < ((k : ℝ) + 1) - q := by
    rw [Int.cast_add, Int.cast_one, abs_of_neg (sub_neg.mpr hqceil)] at hdk1
    linarith
  have hmlo : (k : ℝ) < m := by
    have hm' := (abs_lt.mp hmq).1
    linarith
  have hmhi : m < (k : ℝ) + 1 := by
    have hm' := (abs_lt.mp hmq).2
    linarith
  have hqlo : (k : ℝ) < q := by linarith
  have hmfloor : ⌊m⌋ = k := Int.floor_eq_iff.mpr ⟨hmlo.le, hmhi⟩
  have hqfloor' : ⌊q⌋ = k := rfl
  have hmceil : ⌈m⌉ = k + 1 := by
    rw [Int.ceil_eq_iff]
    exact ⟨by simpa using hmlo, by simpa using hmhi.le⟩
  have hqceil' : ⌈q⌉ = k + 1 := by
    rw [Int.ceil_eq_iff]
    exact ⟨by simpa using hqlo, by simpa using hqceil.le⟩
  exact ⟨hmfloor.trans hqfloor'.symm, hmceil.trans hqceil'.symm⟩

/-- Residual zero and matching adjacent integers imply the translated
floor/ceiling two-value event. -/
lemma mem_twoValueEvent_of_roundingResidual_eq_zero
    {η : ℤ → ℤ} {a r : ℤ} {h : ℕ} {p : ℝ}
    {m : ℝ} (hfloor : ⌊m⌋ = ⌊(h : ℝ) * p⌋)
    (hceilq : ⌈(h : ℝ) * p⌉ = ⌊(h : ℝ) * p⌋ + 1)
    (hr : roundingResidual (integerWindowCount η (a + r) h) m = 0) :
    translateConfiguration a η ∈ twoValueEvent p r h := by
  change (∑ i ∈ Finset.Ico r (r + (h : ℤ)), translateConfiguration a η i) =
    ⌊(h : ℝ) * p⌋ ∨
    (∑ i ∈ Finset.Ico r (r + (h : ℤ)), translateConfiguration a η i) =
      ⌈(h : ℝ) * p⌉
  rw [← integerWindowCount_translateConfiguration]
  rcases (roundingResidual_eq_zero_iff _ _).mp hr with hN | hN
  · exact Or.inl (hN.trans hfloor)
  · exact Or.inr (by rw [hN, hfloor, hceilq])

/-- Twice the central bad-window sum is at most the shifted residual energy.
The comparison hypothesis is only needed at sites in the bulk margin. -/
lemma two_mul_centralBadWindowSum_le_residualEnergy
    (R : ℕ) (t : ℝ) (η : ℤ → ℤ) (ρ : ℤ → ℝ) (r : ℤ) (h : ℕ)
    (κ δ : ℝ) (hδ : 0 < δ)
    (hcompare : ∀ a ∈ centralSample R, |(a : ℝ) / t| < 2 - κ →
      δ < integerDist ((h : ℝ) * arcsineDensity ((a : ℝ) / t)) →
      ⌊referenceWindowMean ρ (a + r) h⌋ =
        ⌊(h : ℝ) * arcsineDensity ((a : ℝ) / t)⌋ ∧
      ⌈referenceWindowMean ρ (a + r) h⌉ =
        ⌈(h : ℝ) * arcsineDensity ((a : ℝ) / t)⌉) :
    2 * (∑ a ∈ centralSample R,
      if |(a : ℝ) / t| < 2 - κ ∧
        δ < integerDist ((h : ℝ) * arcsineDensity ((a : ℝ) / t)) ∧
        translateConfiguration a η ∉
          twoValueEvent (arcsineDensity ((a : ℝ) / t)) r h
      then (1 : ℝ) else 0) ≤ centralResidualEnergy R r h η ρ := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  by_cases hbad : |(a : ℝ) / t| < 2 - κ ∧
      δ < integerDist ((h : ℝ) * arcsineDensity ((a : ℝ) / t)) ∧
      translateConfiguration a η ∉
        twoValueEvent (arcsineDensity ((a : ℝ) / t)) r h
  · simp [hbad]
    apply two_le_roundingResidual_of_ne_zero
    intro hr
    apply hbad.2.2
    have hqint : (h : ℝ) * arcsineDensity ((a : ℝ) / t) ∉ Set.range Int.cast := by
      rintro ⟨z, hz⟩
      have hd := hbad.2.1
      rw [← hz] at hd
      simp [integerDist] at hd
      linarith
    have hqceil := (Int.ceil_eq_floor_add_one_iff_notMem
      ((h : ℝ) * arcsineDensity ((a : ℝ) / t))).mpr hqint
    exact mem_twoValueEvent_of_roundingResidual_eq_zero
      (hcompare a ha hbad.1 hbad.2.1).1 hqceil hr
  · simp [hbad]
    exact roundingResidual_nonneg _ _

/-- Normalized form of the deterministic residual count bound. -/
lemma centralBadWindowFraction_le_residualFraction
    (R : ℕ) (hR : 0 < R) (t : ℝ) (η : ℤ → ℤ) (ρ : ℤ → ℝ)
    (r : ℤ) (h : ℕ) (κ δ : ℝ) (hδ : 0 < δ)
    (hcompare : ∀ a ∈ centralSample R, |(a : ℝ) / t| < 2 - κ →
      δ < integerDist ((h : ℝ) * arcsineDensity ((a : ℝ) / t)) →
      ⌊referenceWindowMean ρ (a + r) h⌋ =
        ⌊(h : ℝ) * arcsineDensity ((a : ℝ) / t)⌋ ∧
      ⌈referenceWindowMean ρ (a + r) h⌉ =
        ⌈(h : ℝ) * arcsineDensity ((a : ℝ) / t)⌉) :
    ((2 * (R : ℝ))⁻¹) * ∑ a ∈ centralSample R,
      (if |(a : ℝ) / t| < 2 - κ ∧
        δ < integerDist ((h : ℝ) * arcsineDensity ((a : ℝ) / t)) ∧
        translateConfiguration a η ∉
          twoValueEvent (arcsineDensity ((a : ℝ) / t)) r h
      then (1 : ℝ) else 0) ≤
      (((2 * (R : ℝ))⁻¹) * centralResidualEnergy R r h η ρ) / 2 := by
  have hbound := two_mul_centralBadWindowSum_le_residualEnergy R t η ρ r h κ δ hδ hcompare
  have hN : 0 ≤ ((2 * (R : ℝ))⁻¹) := by positivity
  have hle : (∑ a ∈ centralSample R,
      if |(a : ℝ) / t| < 2 - κ ∧
        δ < integerDist ((h : ℝ) * arcsineDensity ((a : ℝ) / t)) ∧
        translateConfiguration a η ∉
          twoValueEvent (arcsineDensity ((a : ℝ) / t)) r h
      then (1 : ℝ) else 0) ≤ centralResidualEnergy R r h η ρ / 2 := by linarith
  calc
    _ ≤ ((2 * (R : ℝ))⁻¹) * (centralResidualEnergy R r h η ρ / 2) :=
      mul_le_mul_of_nonneg_left hle hN
    _ = _ := by ring

/-- Residual-energy limit implies the actual two-value bad-fraction limit.
The only remaining analytical input is the eventual reference-mean comparison. -/
theorem tendsto_centralBadWindowFraction_of_residual
    (R : ℕ → ℕ) (hR : ∀ n, 0 < R n) (t : ℕ → ℝ)
    (η : ℕ → ℤ → ℤ) (ρ : ℕ → ℤ → ℝ) (r : ℤ) (h : ℕ) (κ δ : ℝ) (hδ : 0 < δ)
    (henergy : Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) *
      centralResidualEnergy (R n) r h (η n) (ρ n)) atTop (𝓝 0))
    (hcompare : ∀ᶠ n in atTop, ∀ a ∈ centralSample (R n),
      |(a : ℝ) / t n| < 2 - κ →
      δ < integerDist ((h : ℝ) * arcsineDensity ((a : ℝ) / t n)) →
      ⌊referenceWindowMean (ρ n) (a + r) h⌋ =
        ⌊(h : ℝ) * arcsineDensity ((a : ℝ) / t n)⌋ ∧
      ⌈referenceWindowMean (ρ n) (a + r) h⌉ =
        ⌈(h : ℝ) * arcsineDensity ((a : ℝ) / t n)⌉) :
    Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * ∑ a ∈ centralSample (R n),
      if |(a : ℝ) / t n| < 2 - κ ∧
        δ < integerDist ((h : ℝ) * arcsineDensity ((a : ℝ) / t n)) ∧
        translateConfiguration a (η n) ∉
          twoValueEvent (arcsineDensity ((a : ℝ) / t n)) r h
      then (1 : ℝ) else 0) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [] with n
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro a ha
    split_ifs <;> norm_num
  · filter_upwards [hcompare] with n hn
    exact centralBadWindowFraction_le_residualFraction (R n) (hR n) (t n)
      (η n) (ρ n) r h κ δ hδ hn
  · simpa using henergy.div_const 2

end LargestTypicalDegrees
