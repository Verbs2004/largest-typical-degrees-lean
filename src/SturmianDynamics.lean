import LargestTypicalDegrees
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.Floor

/-!
# Mechanical Sturmian configurations and their phase dynamics
-/

noncomputable section

open Set Function Filter MeasureTheory MeasureTheory.Measure Finset
open scoped Pointwise Topology ENNReal BigOperators

namespace LargestTypicalDegrees

/-- The one-step left shift on bilateral integer configurations. -/
def configurationShift (eta : ℤ → ℤ) : ℤ → ℤ := fun j => eta (j + 1)

@[simp] lemma configurationShift_apply (eta : ℤ → ℤ) (j : ℤ) :
    configurationShift eta j = eta (j + 1) := rfl

lemma measurable_configurationShift : Measurable configurationShift := by
  apply measurable_pi_lambda
  intro j
  exact measurable_pi_apply (j + 1)

/-- Balancedness is invariant under the shift. -/
lemma twoValueBalanced_shift {eta : ℤ → ℤ} {p : ℝ}
    (hb : TwoValueBalanced eta p) : TwoValueBalanced (configurationShift eta) p := by
  intro r h hh
  have hsum :
      (∑ i ∈ Ico r (r + (h : ℤ)), configurationShift eta i) =
        ∑ i ∈ Ico (r + 1) ((r + 1) + (h : ℤ)), eta i := by
    simp only [configurationShift_apply]
    convert (Finset.sum_Ico_add' eta r (r + (h : ℤ)) 1) using 1
    all_goals ring
  rw [hsum]
  exact hb (r + 1) h hh

@[simp] lemma partialSums_one (eta : ℤ → ℤ) : partialSums eta 1 = eta 0 := by
  simpa using partialSums_step eta 0

/-- Cumulative sums for the shifted configuration are the original cumulative
sums based at `1` instead of `0`. -/
lemma partialSums_shift (eta : ℤ → ℤ) (j : ℤ) :
    partialSums (configurationShift eta) j = partialSums eta (j + 1) - partialSums eta 1 := by
  induction j using Int.induction_on with
  | zero => simp
  | succ n ih =>
      have hs := partialSums_step (configurationShift eta) (n : ℤ)
      have he := partialSums_step eta ((n : ℤ) + 1)
      simp only [configurationShift_apply] at hs
      omega
  | pred n ih =>
      have hs := partialSums_step (configurationShift eta) (-(n : ℤ) - 1)
      have he := partialSums_step eta (-(n : ℤ))
      simp only [configurationShift_apply] at hs
      have hidx : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by ring
      rw [hidx] at hs
      rw [hidx]
      omega

/-- The discrepancy transforms by translation after a shift. -/
lemma sturmDiscrepancy_shift (eta : ℤ → ℤ) (p : ℝ) (j : ℤ) :
    sturmDiscrepancy (configurationShift eta) p j =
      sturmDiscrepancy eta p (j + 1) + p - (eta 0 : ℝ) := by
  unfold sturmDiscrepancy
  rw [partialSums_shift, partialSums_one]
  push_cast
  ring

/-- The supremum defining the Sturmian phase transforms by the same
translation. -/
lemma sturmBeta_shift {eta : ℤ → ℤ} {p : ℝ}
    (hp : Irrational p) (hb : TwoValueBalanced eta p) :
    sturmBeta (configurationShift eta) p = sturmBeta eta p + p - (eta 0 : ℝ) := by
  have hbs := twoValueBalanced_shift hb
  apply le_antisymm
  · change sSup (Set.range (sturmDiscrepancy (configurationShift eta) p)) ≤ _
    apply csSup_le (Set.range_nonempty _)
    rintro y ⟨j, rfl⟩
    rw [sturmDiscrepancy_shift]
    have hle := balanced_discrepancy_le_beta hp hb (j + 1)
    linarith
  · have hle : sturmBeta eta p ≤
        sturmBeta (configurationShift eta) p - (p - (eta 0 : ℝ)) := by
      change sSup (Set.range (sturmDiscrepancy eta p)) ≤ _
      apply csSup_le (Set.range_nonempty _)
      rintro y ⟨j, rfl⟩
      have hj := balanced_discrepancy_le_beta hp hbs (j - 1)
      have hid := sturmDiscrepancy_shift eta p (j - 1)
      have hidx : j - 1 + 1 = j := by ring
      rw [hidx] at hid
      linarith
    linarith

/-- The fractional phase transforms exactly under a shift. -/
lemma sturmTheta_shift {eta : ℤ → ℤ} {p : ℝ}
    (hp : Irrational p) (hb : TwoValueBalanced eta p) :
    sturmTheta (configurationShift eta) p = Int.fract (sturmTheta eta p + p) := by
  unfold sturmTheta
  rw [sturmBeta_shift hp hb]
  have hbeta := Int.floor_add_fract (sturmBeta eta p)
  have heq : sturmBeta eta p + p - (eta 0 : ℝ) =
      (Int.fract (sturmBeta eta p) + p) + ((⌊sturmBeta eta p⌋ - eta 0 : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [heq, Int.fract_add_intCast]

/-- The phase of a configuration on the unit additive circle. -/
def sturmPhase (p : ℝ) (eta : ℤ → ℤ) : AddCircle (1 : ℝ) :=
  (sturmTheta eta p : ℝ)

/-- Shifting a balanced configuration adds `p` to its phase modulo one. -/
lemma sturmPhase_shift {eta : ℤ → ℤ} {p : ℝ}
    (hp : Irrational p) (hb : TwoValueBalanced eta p) :
    sturmPhase p (configurationShift eta) = (p : AddCircle (1 : ℝ)) + sturmPhase p eta := by
  unfold sturmPhase
  rw [sturmTheta_shift hp hb]
  rw [← AddCircle.coe_add]
  have hf := Int.fract_add_floor (sturmTheta eta p + p)
  have hz : (((⌊sturmTheta eta p + p⌋ : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨⌊sturmTheta eta p + p⌋, by simp⟩
  apply_fun (fun x : ℝ => (x : AddCircle (1 : ℝ))) at hf
  rw [add_comm p (sturmTheta eta p)]
  simpa only [AddCircle.coe_add, hz, add_zero] using hf

lemma measurable_partialSums (j : ℤ) : Measurable (fun eta : ℤ → ℤ => partialSums eta j) := by
  cases j <;> simp [partialSums] <;> fun_prop

lemma measurable_sturmDiscrepancy (p : ℝ) (j : ℤ) :
    Measurable (fun eta : ℤ → ℤ => sturmDiscrepancy eta p j) := by
  unfold sturmDiscrepancy
  exact ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
    (measurable_partialSums j)).sub measurable_const

lemma measurable_sturmBeta (p : ℝ) : Measurable (fun eta : ℤ → ℤ => sturmBeta eta p) := by
  change Measurable (fun eta : ℤ → ℤ => ⨆ j, sturmDiscrepancy eta p j)
  exact Measurable.iSup (measurable_sturmDiscrepancy p)

lemma measurable_sturmTheta (p : ℝ) : Measurable (fun eta : ℤ → ℤ => sturmTheta eta p) := by
  exact measurable_fract.comp (measurable_sturmBeta p)

lemma measurable_sturmPhase (p : ℝ) : Measurable (sturmPhase p) := by
  exact AddCircle.measurable_mk'.comp (measurable_sturmTheta p)

/-- The mechanical word with density `p` and real phase `theta`. -/
def mechanicalReal (p theta : ℝ) : ℤ → ℤ := fun j =>
  ⌊((j + 1 : ℤ) : ℝ) * p + theta⌋ - ⌊(j : ℝ) * p + theta⌋

lemma mechanicalReal_periodic (p : ℝ) : Function.Periodic (mechanicalReal p) 1 := by
  intro theta
  funext j
  simp only [mechanicalReal]
  have h0 : (j : ℝ) * p + (theta + 1) = (j : ℝ) * p + theta + (1 : ℤ) := by
    push_cast
    ring
  have h1 : ((j + 1 : ℤ) : ℝ) * p + (theta + 1) =
      ((j + 1 : ℤ) : ℝ) * p + theta + (1 : ℤ) := by
    push_cast
    ring
  rw [h0, h1, Int.floor_add_intCast, Int.floor_add_intCast]
  ring

/-- The mechanical Sturmian configuration parameterized by a circle phase. -/
def sturmConfiguration (p : ℝ) : AddCircle (1 : ℝ) → (ℤ → ℤ) :=
  (mechanicalReal_periodic p).lift

@[simp] lemma sturmConfiguration_coe (p theta : ℝ) :
    sturmConfiguration p (theta : AddCircle (1 : ℝ)) = mechanicalReal p theta :=
  (mechanicalReal_periodic p).lift_coe theta

lemma measurable_sturmConfiguration (p : ℝ) : Measurable (sturmConfiguration p) := by
  apply measurable_pi_lambda
  intro j
  rw [measurable_from_quotient]
  change Measurable (fun theta : ℝ =>
    ⌊((j + 1 : ℤ) : ℝ) * p + theta⌋ - ⌊(j : ℝ) * p + theta⌋)
  fun_prop

/-- The canonical Sturmian law: normalized Haar measure pushed forward by the
mechanical-configuration map. -/
def sturmLaw (p : ℝ) : Measure (ℤ → ℤ) :=
  Measure.map (sturmConfiguration p) (AddCircle.haarAddCircle (T := (1 : ℝ)))

instance (p : ℝ) : IsProbabilityMeasure (sturmLaw p) :=
  Measure.isProbabilityMeasure_map (measurable_sturmConfiguration p).aemeasurable

end LargestTypicalDegrees
