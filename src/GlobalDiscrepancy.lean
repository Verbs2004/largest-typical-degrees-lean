import GeneralLocalHookCounts

/-!
# Global exterior-discrepancy and hook-count bounds

This module isolates the deterministic exterior error in the maximal-degree
proof.  It uses no asymptotic hypotheses.  The canonical cardinality box makes
all sums finite, while the exact zero-charge identity relates the two exterior
arms to cumulative discrepancy.
-/

noncomputable section

open Function Finset
open scoped BigOperators Topology

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

/-- Cumulative Maya-minus-vacuum discrepancy, normalized to vanish at the left
edge of the canonical cardinality box. -/
noncomputable def mayaCumulativeDiscrepancy (μ : YoungDiagram) (j : ℤ) : ℝ :=
  ∑ i ∈ Ico (-(μ.card : ℤ)) j, ((eta μ i : ℝ) - (vacuum i : ℝ))

/-- The cumulative discrepancy vanishes at the left edge. -/
@[simp] theorem mayaCumulativeDiscrepancy_left (μ : YoungDiagram) :
    mayaCumulativeDiscrepancy μ (-(μ.card : ℤ)) = 0 := by
  simp [mayaCumulativeDiscrepancy]

/-- The canonical integer box is the half-open interval ending at `card + 1`. -/
theorem siteBox_card_eq_Ico (μ : YoungDiagram) :
    siteBox μ.card = Ico (-(μ.card : ℤ)) ((μ.card : ℤ) + 1) := by
  ext i
  simp only [siteBox, mem_Icc, mem_Ico]
  omega

/-- Zero net charge is precisely vanishing of the cumulative discrepancy at
the right edge of the canonical box. -/
@[simp] theorem mayaCumulativeDiscrepancy_right (μ : YoungDiagram) :
    mayaCumulativeDiscrepancy μ ((μ.card : ℤ) + 1) = 0 := by
  rw [mayaCumulativeDiscrepancy, ← siteBox_card_eq_Ico]
  exact maya_netCharge_etaBox μ

/-- Splitting a finite interval sum at an intermediate integer. -/
theorem sum_Ico_sub_sum_Ico_of_le {f : ℤ → ℝ} {a b c : ℤ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ i ∈ Ico a c, f i) - (∑ i ∈ Ico a b, f i) = ∑ i ∈ Ico b c, f i := by
  rw [← Ico_union_Ico_eq_Ico hab hbc,
    Finset.sum_union (Ico_disjoint_Ico_consecutive a b c)]
  ring

/-- A right interval sum is the difference of the corresponding cumulative
discrepancies. -/
theorem sum_Ico_eq_mayaCumulativeDiscrepancy_sub (μ : YoungDiagram) {a b : ℤ}
    (ha : -(μ.card : ℤ) ≤ a) (hab : a ≤ b) :
    (∑ i ∈ Ico a b, ((eta μ i : ℝ) - (vacuum i : ℝ))) =
      mayaCumulativeDiscrepancy μ b - mayaCumulativeDiscrepancy μ a := by
  exact (sum_Ico_sub_sum_Ico_of_le ha hab).symm

/-- Left exterior vacuum defects: holes at negative sites where the vacuum has
particles. -/
def leftExteriorVacuumDefects (μ : YoungDiagram) (R : ℕ) : Finset ℤ :=
  (Ico (-(μ.card : ℤ)) (-(R : ℤ))).filter fun i => eta μ i = 0

/-- Right exterior vacuum defects: particles at nonnegative sites where the
vacuum has holes. -/
def rightExteriorVacuumDefects (μ : YoungDiagram) (R : ℕ) : Finset ℤ :=
  (Ico (R : ℤ) ((μ.card : ℤ) + 1)).filter fun i => eta μ i = 1

/-- Total number of vacuum discrepancies outside `[-R,R)`.  Defects outside
the canonical cardinality box are impossible, so the two finite arms count all
of them. -/
def exteriorVacuumDefectCount (μ : YoungDiagram) (R : ℕ) : ℕ :=
  (leftExteriorVacuumDefects μ R).card + (rightExteriorVacuumDefects μ R).card

/-- On the left exterior arm, the summed charge is exactly minus the defect
count. -/
theorem sum_leftExterior_charge (μ : YoungDiagram) (R : ℕ) :
    (∑ i ∈ Ico (-(μ.card : ℤ)) (-(R : ℤ)),
      ((eta μ i : ℝ) - (vacuum i : ℝ))) =
        -(leftExteriorVacuumDefects μ R).card := by
  classical
  rw [leftExteriorVacuumDefects, Finset.card_filter]
  push_cast
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi0 : i < 0 := by
    have hi' := Finset.mem_Ico.mp hi
    have hR : (0 : ℤ) ≤ (R : ℤ) := by positivity
    omega
  rcases eta_eq_zero_or_one μ i with he | he
  · simp [he, vacuum, hi0]
  · simp [he, vacuum, hi0]

/-- The left exterior defect count is minus the cumulative discrepancy at
`-R`. -/
theorem leftExteriorVacuumDefects_card_eq (μ : YoungDiagram) (R : ℕ) :
    (leftExteriorVacuumDefects μ R).card =
      -mayaCumulativeDiscrepancy μ (-(R : ℤ)) := by
  rw [mayaCumulativeDiscrepancy, sum_leftExterior_charge]
  ring

/-- On the right exterior arm, the summed charge is exactly the defect count. -/
theorem sum_rightExterior_charge (μ : YoungDiagram) (R : ℕ) :
    (∑ i ∈ Ico (R : ℤ) ((μ.card : ℤ) + 1),
      ((eta μ i : ℝ) - (vacuum i : ℝ))) =
        (rightExteriorVacuumDefects μ R).card := by
  classical
  rw [rightExteriorVacuumDefects, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have hi0 : ¬ i < 0 := by
    have hi' := Finset.mem_Ico.mp hi
    have hR : (0 : ℤ) ≤ (R : ℤ) := by positivity
    omega
  rcases eta_eq_zero_or_one μ i with he | he
  · simp [he, vacuum, hi0]
  · simp [he, vacuum, hi0]

/-- The right exterior defect count is minus the cumulative discrepancy at
`R`, using zero net charge. -/
theorem rightExteriorVacuumDefects_card_eq (μ : YoungDiagram) {R : ℕ}
    (hR : R ≤ μ.card) :
    (rightExteriorVacuumDefects μ R).card =
      -mayaCumulativeDiscrepancy μ (R : ℤ) := by
  have hlow : -(μ.card : ℤ) ≤ (R : ℤ) := by
    have hc : (0 : ℤ) ≤ (μ.card : ℤ) := by positivity
    have hr : (0 : ℤ) ≤ (R : ℤ) := by positivity
    omega
  have hhigh : (R : ℤ) ≤ (μ.card : ℤ) + 1 := by exact_mod_cast (Nat.le_succ_of_le hR)
  have hsplit := sum_Ico_eq_mayaCumulativeDiscrepancy_sub μ hlow hhigh
  rw [sum_rightExterior_charge, mayaCumulativeDiscrepancy_right] at hsplit
  linarith

/-- The two finite arms classify exactly the vacuum discrepancies outside
`[-R,R)`.  In particular, a discrepancy beyond the cardinality box is
impossible; this is not an extra support hypothesis. -/
theorem exterior_vacuumDefect_iff (μ : YoungDiagram) (R : ℕ) (i : ℤ) :
    (i ∉ Ico (-(R : ℤ)) (R : ℤ) ∧ eta μ i ≠ vacuum i) ↔
      i ∈ leftExteriorVacuumDefects μ R ∨ i ∈ rightExteriorVacuumDefects μ R := by
  classical
  constructor
  · rintro ⟨hi, hdef⟩
    have hiBox : i ∈ siteBox μ.card := by
      by_contra hiBox
      exact hdef (eta_eq_vacuum_of_notMem_siteBox_card hiBox)
    have hiBox' := hiBox
    simp only [siteBox, mem_Icc] at hiBox'
    by_cases hiL : i < -(R : ℤ)
    · left
      have hi0 : i < 0 := by
        have hR : (0 : ℤ) ≤ (R : ℤ) := by positivity
        omega
      have heta : eta μ i = 0 := by
        rcases eta_eq_zero_or_one μ i with he | he
        · exact he
        · exfalso
          apply hdef
          simp [he, vacuum, hi0]
      simp only [leftExteriorVacuumDefects, mem_filter, mem_Ico]
      exact ⟨⟨hiBox'.1, hiL⟩, heta⟩
    · right
      have hiR : (R : ℤ) ≤ i := by
        simp only [mem_Ico, not_and_or, not_le] at hi
        rcases hi with hi | hi
        · contradiction
        · exact le_of_not_gt hi
      have hi0 : ¬ i < 0 := by
        have hR : (0 : ℤ) ≤ (R : ℤ) := by positivity
        omega
      have heta : eta μ i = 1 := by
        rcases eta_eq_zero_or_one μ i with he | he
        · exfalso
          apply hdef
          simp [he, vacuum, hi0]
        · exact he
      simp only [rightExteriorVacuumDefects, mem_filter, mem_Ico]
      exact ⟨⟨hiR, by omega⟩, heta⟩
  · rintro (hi | hi)
    · simp only [leftExteriorVacuumDefects, mem_filter, mem_Ico] at hi
      have hi0 : i < 0 := by
        have hR : (0 : ℤ) ≤ (R : ℤ) := by positivity
        omega
      constructor
      · simp only [mem_Ico, not_and_or, not_le]
        exact Or.inl hi.1.2
      · simp [hi.2, vacuum, hi0]
    · simp only [rightExteriorVacuumDefects, mem_filter, mem_Ico] at hi
      have hi0 : ¬ i < 0 := by
        have hR : (0 : ℤ) ≤ (R : ℤ) := by positivity
        omega
      constructor
      · simp only [mem_Ico, not_and_or, not_le]
        exact Or.inr (not_lt_of_ge hi.1.1)
      · simp [hi.2, vacuum, hi0]

/-- The two exterior arms are each controlled by the cumulative discrepancy. -/
theorem exteriorVacuumDefectCount_le_two_mul (μ : YoungDiagram) {R : ℕ}
    (hR : R ≤ μ.card) (B : ℝ)
    (hleft : |mayaCumulativeDiscrepancy μ (-(R : ℤ))| ≤ B)
    (hright : |mayaCumulativeDiscrepancy μ (R : ℤ)| ≤ B) :
    (exteriorVacuumDefectCount μ R : ℝ) ≤ 2 * B := by
  have hl := (abs_le.mp hleft).1
  have hr := (abs_le.mp hright).1
  have hl' : (leftExteriorVacuumDefects μ R).card ≤ B := by
    rw [leftExteriorVacuumDefects_card_eq]
    linarith
  have hr' : (rightExteriorVacuumDefects μ R).card ≤ B := by
    rw [rightExteriorVacuumDefects_card_eq μ hR]
    linarith
  unfold exteriorVacuumDefectCount
  push_cast
  linarith

/-- Hook starts in the central interval `[-R,R)`. -/
def centralMayaHookStarts (μ : YoungDiagram) (R : ℕ) (k : ℕ) : Finset ℤ :=
  (mayaHookStarts μ k).filter fun a => a ∈ Ico (-(R : ℤ)) (R : ℤ)

/-- Hook starts outside the central interval `[-R,R)`. -/
def exteriorMayaHookStarts (μ : YoungDiagram) (R : ℕ) (k : ℕ) : Finset ℤ :=
  (mayaHookStarts μ k).filter fun a => a ∉ Ico (-(R : ℤ)) (R : ℤ)

/-- Exact central/exterior decomposition of every fixed-length hook count. -/
theorem hookCount_eq_central_add_exterior (μ : YoungDiagram) (R : ℕ) (k : ℕ) :
    hookCount μ k = (centralMayaHookStarts μ R k).card +
      (exteriorMayaHookStarts μ R k).card := by
  rw [hookCount_eq_card_mayaHookStarts]
  exact (Finset.card_filter_add_card_filter_not
    (s := mayaHookStarts μ k) (fun a => a ∈ Ico (-(R : ℤ)) (R : ℤ))).symm

/-- The central count is an empirical sum of translated hook events over
exactly `[-R,R)`; no larger cardinality box appears in the resulting input. -/
theorem centralMayaHookStarts_card_eq_sum (μ : YoungDiagram) (R : ℕ) (k : ℕ) :
    (centralMayaHookStarts μ R k).card =
      ∑ a ∈ Ico (-(R : ℤ)) (R : ℤ),
        if translateConfiguration a (eta μ) ∈ hookEvent k then 1 else 0 := by
  classical
  have hset : centralMayaHookStarts μ R k =
      (Ico (-(R : ℤ)) (R : ℤ)).filter fun a =>
        hole μ a ∧ particle μ (a + (k : ℤ)) := by
    ext a
    simp only [centralMayaHookStarts, mem_filter, mem_mayaHookStarts, mem_Ico]
    constructor
    · rintro ⟨⟨haBox, haEvent⟩, haCentral⟩
      exact ⟨haCentral, haEvent⟩
    · rintro ⟨haCentral, haEvent⟩
      have hk : 0 < k := by
        by_contra! hk
        have hk0 : k = 0 := by omega
        subst k
        simp only [Nat.cast_zero, add_zero] at haEvent
        exact haEvent.1 haEvent.2
      have hinv : a < a + (k : ℤ) ∧ particle μ (a + (k : ℤ)) ∧ hole μ a :=
        ⟨by omega, haEvent.2, haEvent.1⟩
      have haBox := mayaPair_mem_siteBox_card μ ⟨(a + (k : ℤ), a), hinv⟩
      exact ⟨⟨(Finset.mem_product.mp haBox).2, haEvent⟩, haCentral⟩
  rw [hset, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro a ha
  rw [translateConfiguration_eta_mem_hookEvent]
  by_cases h : hole μ a ∧ particle μ (a + (k : ℤ)) <;> simp [h]

/-- The left and right parts of the exterior hook-start set. -/
def leftExteriorMayaHookStarts (μ : YoungDiagram) (R : ℕ) (k : ℕ) : Finset ℤ :=
  (mayaHookStarts μ k).filter fun a => a < -(R : ℤ)

def rightExteriorMayaHookStarts (μ : YoungDiagram) (R : ℕ) (k : ℕ) : Finset ℤ :=
  (mayaHookStarts μ k).filter fun a => (R : ℤ) ≤ a

/-- Exterior hook starts split into the two arms. -/
theorem exteriorMayaHookStarts_card_eq (μ : YoungDiagram) (R : ℕ) (k : ℕ) :
    (exteriorMayaHookStarts μ R k).card =
      (leftExteriorMayaHookStarts μ R k).card +
        (rightExteriorMayaHookStarts μ R k).card := by
  classical
  have hdisj : Disjoint (leftExteriorMayaHookStarts μ R k)
      (rightExteriorMayaHookStarts μ R k) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    simp only [leftExteriorMayaHookStarts, rightExteriorMayaHookStarts,
      mem_filter] at ha hb
    omega
  have hunion : leftExteriorMayaHookStarts μ R k ∪
      rightExteriorMayaHookStarts μ R k = exteriorMayaHookStarts μ R k := by
    ext a
    simp only [leftExteriorMayaHookStarts, rightExteriorMayaHookStarts,
      exteriorMayaHookStarts, mem_union, mem_filter, mem_Ico, not_and_or,
      not_le]
    constructor
    · rintro (⟨ha, hl⟩ | ⟨ha, hr⟩)
      · exact ⟨ha, Or.inl hl⟩
      · exact ⟨ha, Or.inr (not_lt_of_ge hr)⟩
    · rintro ⟨ha, hl | hr⟩
      · exact Or.inl ⟨ha, hl⟩
      · exact Or.inr ⟨ha, le_of_not_gt hr⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-- Every left exterior hook start is itself a left vacuum defect. -/
theorem leftExteriorMayaHookStarts_card_le (μ : YoungDiagram) (R : ℕ) (k : ℕ) :
    (leftExteriorMayaHookStarts μ R k).card ≤
      (leftExteriorVacuumDefects μ R).card := by
  classical
  apply Finset.card_le_card
  intro a ha
  simp only [leftExteriorMayaHookStarts, mem_filter] at ha
  have haHook := mem_mayaHookStarts.mp ha.1
  have haBox := haHook.1
  simp only [siteBox, mem_Icc] at haBox
  simp only [leftExteriorVacuumDefects, mem_filter, mem_Ico]
  exact ⟨⟨haBox.1, ha.2⟩, eta_eq_zero_of_hole haHook.2.1⟩

/-- On the right, shifting a hook start by its length injects it into the
right vacuum defects. -/
theorem rightExteriorMayaHookStarts_card_le (μ : YoungDiagram) (R : ℕ) (k : ℕ) :
    (rightExteriorMayaHookStarts μ R k).card ≤
      (rightExteriorVacuumDefects μ R).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun a => a + (k : ℤ))
  · intro a ha
    simp only [rightExteriorMayaHookStarts, mem_filter, mem_coe] at ha
    have haHook := mem_mayaHookStarts.mp ha.1
    have hp := haHook.2.2
    have hupper : a + (k : ℤ) < (μ.card : ℤ) + 1 := by
      have hpa := particle_lt_rowLen_zero hp
      have hcard := rowLen_le_card μ 0
      omega
    simp only [rightExteriorVacuumDefects, mem_filter, mem_Ico, mem_coe]
    have hk : (0 : ℤ) ≤ (k : ℤ) := by positivity
    exact ⟨⟨by omega, hupper⟩, eta_eq_one_of_particle hp⟩
  · intro a _ b _ hab
    dsimp only at hab
    omega

/-- Exterior fixed-length hooks are controlled by exterior vacuum defects. -/
theorem exteriorMayaHookStarts_card_le_defects (μ : YoungDiagram) (R : ℕ) (k : ℕ) :
    (exteriorMayaHookStarts μ R k).card ≤ exteriorVacuumDefectCount μ R := by
  rw [exteriorMayaHookStarts_card_eq, exteriorVacuumDefectCount]
  exact Nat.add_le_add (leftExteriorMayaHookStarts_card_le μ R k)
    (rightExteriorMayaHookStarts_card_le μ R k)

/-- **Global exterior hook-count estimate.**  At most twice the cumulative
discrepancy bound can escape the central box, for every fixed hook length. -/
theorem exteriorMayaHookStarts_card_le_two_mul (μ : YoungDiagram) {R : ℕ}
    (hR : R ≤ μ.card) (k : ℕ) (B : ℝ)
    (hleft : |mayaCumulativeDiscrepancy μ (-(R : ℤ))| ≤ B)
    (hright : |mayaCumulativeDiscrepancy μ (R : ℤ)| ≤ B) :
    (exteriorMayaHookStarts μ R k).card ≤ 2 * B := by
  calc
    ((exteriorMayaHookStarts μ R k).card : ℝ) ≤ (exteriorVacuumDefectCount μ R : ℝ) := by
      exact_mod_cast exteriorMayaHookStarts_card_le_defects μ R k
    _ ≤ 2 * B := exteriorVacuumDefectCount_le_two_mul μ hR B hleft hright


section GlobalHookCountAssembly

open Filter

/-- Vanishing cumulative-discrepancy scale makes the normalized exterior
hook-count error tend to zero.  The cutoff and comparison scale may vary with
`n`; all finite hypotheses are needed only eventually. -/
theorem tendsto_exteriorMayaHookStarts_card_div
    (μ : ℕ → YoungDiagram) (R : ℕ → ℕ) (B d : ℕ → ℝ) (k : ℕ)
    (hR : ∀ᶠ n in atTop, R n ≤ (μ n).card)
    (hd : ∀ᶠ n in atTop, 0 < d n)
    (hleft : ∀ᶠ n in atTop,
      |mayaCumulativeDiscrepancy (μ n) (-(R n : ℤ))| ≤ B n)
    (hright : ∀ᶠ n in atTop,
      |mayaCumulativeDiscrepancy (μ n) (R n : ℤ)| ≤ B n)
    (hBd : Tendsto (fun n => 2 * B n / d n) atTop (𝓝 0)) :
    Tendsto (fun n => ((exteriorMayaHookStarts (μ n) (R n) k).card : ℝ) / d n)
      atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [hd] with n hn
    exact div_nonneg (Nat.cast_nonneg _) hn.le
  · filter_upwards [hR, hd, hleft, hright] with n hnR hnd hnl hnr
    exact div_le_div_of_nonneg_right
      (exteriorMayaHookStarts_card_le_two_mul (μ n) hnR k (B n) hnl hnr) hnd.le
  · exact hBd

/-- **Global hook-count assembly.**  A normalized central-box limit and an
`o(d)` cumulative-discrepancy bound give the same limit for the full hook
count.  No weak-convergence or maximal-degree hypothesis is hidden here: the
central limit is the sole remaining input. -/
theorem tendsto_hookCount_div_of_central
    (μ : ℕ → YoungDiagram) (R : ℕ → ℕ) (B d : ℕ → ℝ) (k : ℕ) (L : ℝ)
    (hR : ∀ᶠ n in atTop, R n ≤ (μ n).card)
    (hd : ∀ᶠ n in atTop, 0 < d n)
    (hleft : ∀ᶠ n in atTop,
      |mayaCumulativeDiscrepancy (μ n) (-(R n : ℤ))| ≤ B n)
    (hright : ∀ᶠ n in atTop,
      |mayaCumulativeDiscrepancy (μ n) (R n : ℤ)| ≤ B n)
    (hBd : Tendsto (fun n => 2 * B n / d n) atTop (𝓝 0))
    (hcentral : Tendsto
      (fun n => ((centralMayaHookStarts (μ n) (R n) k).card : ℝ) / d n)
      atTop (𝓝 L)) :
    Tendsto (fun n => (hookCount (μ n) k : ℝ) / d n) atTop (𝓝 L) := by
  have he := tendsto_exteriorMayaHookStarts_card_div μ R B d k hR hd hleft hright hBd
  have hs := hcentral.add he
  have heq : (fun n => (hookCount (μ n) k : ℝ) / d n) =
      (fun n => ((centralMayaHookStarts (μ n) (R n) k).card : ℝ) / d n +
        ((exteriorMayaHookStarts (μ n) (R n) k).card : ℝ) / d n) := by
    funext n
    rw [hookCount_eq_central_add_exterior]
    push_cast
    ring
  rw [heq]
  simpa using hs


/-- Empirical-event form of `tendsto_hookCount_div_of_central`.  This is the
final interface for the weak local-limit argument: only convergence of the
central translated-event sums remains to be supplied. -/
theorem tendsto_hookCount_div_of_central_empirical
    (μ : ℕ → YoungDiagram) (R : ℕ → ℕ) (B d : ℕ → ℝ) (k : ℕ) (L : ℝ)
    (hR : ∀ᶠ n in atTop, R n ≤ (μ n).card)
    (hd : ∀ᶠ n in atTop, 0 < d n)
    (hleft : ∀ᶠ n in atTop,
      |mayaCumulativeDiscrepancy (μ n) (-(R n : ℤ))| ≤ B n)
    (hright : ∀ᶠ n in atTop,
      |mayaCumulativeDiscrepancy (μ n) (R n : ℤ)| ≤ B n)
    (hBd : Tendsto (fun n => 2 * B n / d n) atTop (𝓝 0))
    (hcentral : Tendsto
      (fun n => (∑ a ∈ Ico (-(R n : ℤ)) (R n : ℤ),
        if translateConfiguration a (eta (μ n)) ∈ hookEvent k then (1 : ℝ) else 0) / d n)
      atTop (𝓝 L)) :
    Tendsto (fun n => (hookCount (μ n) k : ℝ) / d n) atTop (𝓝 L) := by
  apply tendsto_hookCount_div_of_central μ R B d k L hR hd hleft hright hBd
  have heq : (fun n => ((centralMayaHookStarts (μ n) (R n) k).card : ℝ) / d n) =
      (fun n => (∑ a ∈ Ico (-(R n : ℤ)) (R n : ℤ),
        if translateConfiguration a (eta (μ n)) ∈ hookEvent k then (1 : ℝ) else 0) / d n) := by
    funext n
    rw [centralMayaHookStarts_card_eq_sum]
    push_cast
    simp
  rw [heq]
  exact hcentral

end GlobalHookCountAssembly

end LargestTypicalDegrees
