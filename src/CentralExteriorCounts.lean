import CentralArcsineReference

/-!
# Exterior central counts from cumulative discrepancy

Bad sites in the two exterior open events inject into the accepted left/right
vacuum-defect finsets.  Their cardinalities are exactly the one-sided
cumulative discrepancies, so an `o(R)` discrepancy bound gives both exterior
bad-fraction inputs of the central capstone.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise Real Nat BoundedContinuousFunction

namespace LargestTypicalDegrees

attribute [local instance] Classical.propDecidable

lemma sum_ite_one_eq_card_filter {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (P : ι → Prop) [DecidablePred P] :
    (∑ a ∈ S, if P a then (1 : ℝ) else 0) = ((S.filter P).card : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  simp

/-- A right exterior cutoff puts every bad site in the right vacuum-defect
set. -/
lemma mem_rightExteriorVacuumDefects_of_cutoff (μ : YoungDiagram)
    {R : ℕ} {t : ℝ} {a r : ℤ} {κ : ℝ}
    (hbad : 2 + κ < (a : ℝ) / t ∧ eta μ (a + r) = 1)
    (hcut : (R : ℤ) ≤ a + r) :
    a + r ∈ rightExteriorVacuumDefects μ R := by
  have hi0 : 0 ≤ a + r := by
    have hR : (0 : ℤ) ≤ (R : ℤ) := by positivity
    omega
  have hiBox : a + r ∈ siteBox μ.card := by
    by_contra hbox
    have he := eta_eq_vacuum_of_notMem_siteBox_card hbox
    have hv : vacuum (a + r) = 0 := by simp [vacuum, hi0]
    rw [hv, hbad.2] at he
    norm_num at he
  simp only [siteBox, Finset.mem_Icc] at hiBox
  simp only [rightExteriorVacuumDefects, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨hcut, by omega⟩, hbad.2⟩

/-- A left exterior cutoff puts every bad site in the left vacuum-defect set. -/
lemma mem_leftExteriorVacuumDefects_of_cutoff (μ : YoungDiagram)
    {R : ℕ} {t : ℝ} {a r : ℤ} {κ : ℝ}
    (hbad : (a : ℝ) / t < -2 - κ ∧ eta μ (a + r) = 0)
    (hcut : a + r < -(R : ℤ)) :
    a + r ∈ leftExteriorVacuumDefects μ R := by
  have hi0 : a + r < 0 := by
    have hR : (0 : ℤ) ≤ (R : ℤ) := by positivity
    omega
  have hiBox : a + r ∈ siteBox μ.card := by
    by_contra hbox
    have he := eta_eq_vacuum_of_notMem_siteBox_card hbox
    have hv : vacuum (a + r) = 1 := by simp [vacuum, hi0]
    rw [hv, hbad.2] at he
    norm_num at he
  simp only [siteBox, Finset.mem_Icc] at hiBox
  simp only [leftExteriorVacuumDefects, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨⟨by omega, hcut⟩, hbad.2⟩

/-- Deterministic right bad-fraction bound by the cumulative discrepancy. -/
lemma centralRightBadFraction_le
    (μ : YoungDiagram) (R S : ℕ) (t : ℝ) (r : ℤ) (κ B : ℝ)
    (hRcard : S ≤ μ.card) (hB : |mayaCumulativeDiscrepancy μ (S : ℤ)| ≤ B)
    (hcut : ∀ a ∈ centralSample R,
      2 + κ < (a : ℝ) / t ∧ eta μ (a + r) = 1 → (S : ℤ) ≤ a + r) :
    ((2 * (R : ℝ))⁻¹) * ∑ a ∈ centralSample R,
      (if 2 + κ < (a : ℝ) / t ∧ eta μ (a + r) = 1 then (1 : ℝ) else 0) ≤
        ((2 * (R : ℝ))⁻¹) * B := by
  let U : Finset ℤ := centralSample R
  let P : ℤ → Prop := fun a => 2 + κ < (a : ℝ) / t ∧ eta μ (a + r) = 1
  have hmap : ∀ a ∈ U.filter P, a + r ∈ rightExteriorVacuumDefects μ S := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    exact mem_rightExteriorVacuumDefects_of_cutoff μ ha'.2 (hcut a ha'.1 ha'.2)
  have hcard : (U.filter P).card ≤ (rightExteriorVacuumDefects μ S).card := by
    apply Finset.card_le_card_of_injOn (fun a => a + r) hmap
    intro a ha b hb hab
    exact add_right_cancel hab
  have hsum : (∑ a ∈ centralSample R,
      if 2 + κ < (a : ℝ) / t ∧ eta μ (a + r) = 1 then (1 : ℝ) else 0) =
        ((U.filter P).card : ℝ) := sum_ite_one_eq_card_filter U P
  have hright : ((rightExteriorVacuumDefects μ S).card : ℝ) ≤ B := by
    rw [rightExteriorVacuumDefects_card_eq μ hRcard]
    have h := (abs_le.mp hB).1
    linarith
  rw [hsum]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hcard).trans hright) (by positivity)

/-- Deterministic left bad-fraction bound by the cumulative discrepancy. -/
lemma centralLeftBadFraction_le
    (μ : YoungDiagram) (R S : ℕ) (t : ℝ) (r : ℤ) (κ B : ℝ)
    (hB : |mayaCumulativeDiscrepancy μ (-(S : ℤ))| ≤ B)
    (hcut : ∀ a ∈ centralSample R,
      (a : ℝ) / t < -2 - κ ∧ eta μ (a + r) = 0 → a + r < -(S : ℤ)) :
    ((2 * (R : ℝ))⁻¹) * ∑ a ∈ centralSample R,
      (if (a : ℝ) / t < -2 - κ ∧ eta μ (a + r) = 0 then (1 : ℝ) else 0) ≤
        ((2 * (R : ℝ))⁻¹) * B := by
  let U : Finset ℤ := centralSample R
  let P : ℤ → Prop := fun a => (a : ℝ) / t < -2 - κ ∧ eta μ (a + r) = 0
  have hmap : ∀ a ∈ U.filter P, a + r ∈ leftExteriorVacuumDefects μ S := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    exact mem_leftExteriorVacuumDefects_of_cutoff μ ha'.2 (hcut a ha'.1 ha'.2)
  have hcard : (U.filter P).card ≤ (leftExteriorVacuumDefects μ S).card := by
    apply Finset.card_le_card_of_injOn (fun a => a + r) hmap
    intro a ha b hb hab
    exact add_right_cancel hab
  have hsum : (∑ a ∈ centralSample R,
      if (a : ℝ) / t < -2 - κ ∧ eta μ (a + r) = 0 then (1 : ℝ) else 0) =
        ((U.filter P).card : ℝ) := sum_ite_one_eq_card_filter U P
  have hleft : ((leftExteriorVacuumDefects μ S).card : ℝ) ≤ B := by
    rw [leftExteriorVacuumDefects_card_eq]
    have h := (abs_le.mp hB).1
    linarith
  rw [hsum]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hcard).trans hleft) (by positivity)

/-- Eventually all right exterior bad sites lie beyond the central cutoff. -/
lemma eventually_rightExterior_cutoff
    {C : ℝ} (R : ℕ → ℕ) (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0))
    (hRt : Tendsto (fun n => (R n : ℝ) / t n) atTop (𝓝 C))
    (r : ℤ) (κ : ℝ) (hκ : 0 < κ) (hCκ : C < 2 + κ) :
    ∀ᶠ n in atTop, ∀ a : ℤ, 2 + κ < (a : ℝ) / t n → (R n : ℤ) ≤ a + r := by
  let γ : ℝ := min (κ / 2) ((2 + κ - C) / 2)
  have hγ : 0 < γ := lt_min (by linarith) (by linarith)
  have hγrel : C + γ ≤ 2 + κ - γ := by
    have h := min_le_right (κ / 2) ((2 + κ - C) / 2)
    dsimp [γ]
    linarith
  have hoff : Tendsto (fun n => |(r : ℝ)| / t n) atTop (𝓝 0) := by
    have h : Tendsto (fun n => |(r : ℝ)| * (1 / t n)) atTop (𝓝 (|(r : ℝ)| * 0)) :=
      tendsto_const_nhds.mul ht0
    simpa [div_eq_mul_inv] using h
  filter_upwards [hRt.eventually_lt_const (show C < C + γ by linarith),
    hoff.eventually_lt_const hγ] with n hnR hnr
  intro a ha
  have hrr : |(r : ℝ) / t n| < γ := by
    rw [abs_div, abs_of_pos (ht n)]
    exact hnr
  have hreal : (R n : ℝ) / t n < ((a + r : ℤ) : ℝ) / t n := by
    rw [Int.cast_add, add_div]
    have hrr' := (abs_lt.mp hrr).1
    calc
      (R n : ℝ) / t n < C + γ := hnR
      _ ≤ 2 + κ - γ := hγrel
      _ < (a : ℝ) / t n + (r : ℝ) / t n := by linarith
  have hreal' : (R n : ℝ) < ((a + r : ℤ) : ℝ) :=
    (div_lt_div_iff_of_pos_right (ht n)).mp hreal
  exact_mod_cast hreal'.le

/-- Eventually all left exterior bad sites lie beyond the central cutoff. -/
lemma eventually_leftExterior_cutoff
    {C : ℝ} (R : ℕ → ℕ) (t : ℕ → ℝ) (ht : ∀ n, 0 < t n)
    (ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0))
    (hRt : Tendsto (fun n => (R n : ℝ) / t n) atTop (𝓝 C))
    (r : ℤ) (κ : ℝ) (hκ : 0 < κ) (hCκ : C < 2 + κ) :
    ∀ᶠ n in atTop, ∀ a : ℤ, (a : ℝ) / t n < -2 - κ → a + r < -(R n : ℤ) := by
  let γ : ℝ := min (κ / 2) ((2 + κ - C) / 2)
  have hγ : 0 < γ := lt_min (by linarith) (by linarith)
  have hγrel : -2 - κ + γ ≤ -C - γ := by
    have h := min_le_right (κ / 2) ((2 + κ - C) / 2)
    dsimp [γ]
    linarith
  have hoff : Tendsto (fun n => |(r : ℝ)| / t n) atTop (𝓝 0) := by
    have h : Tendsto (fun n => |(r : ℝ)| * (1 / t n)) atTop (𝓝 (|(r : ℝ)| * 0)) :=
      tendsto_const_nhds.mul ht0
    simpa [div_eq_mul_inv] using h
  filter_upwards [hRt.eventually_lt_const (show C < C + γ by linarith),
    hoff.eventually_lt_const hγ] with n hnR hnr
  intro a ha
  have hrr : |(r : ℝ) / t n| < γ := by
    rw [abs_div, abs_of_pos (ht n)]
    exact hnr
  have hreal : ((a + r : ℤ) : ℝ) / t n < -(R n : ℝ) / t n := by
    rw [Int.cast_add, add_div]
    have hrr' := (abs_lt.mp hrr).2
    calc
      (a : ℝ) / t n + (r : ℝ) / t n < -2 - κ + γ := by linarith
      _ ≤ -C - γ := hγrel
      _ < -(R n : ℝ) / t n := by
        have hnR' : (R n : ℝ) / t n < C + γ := hnR
        rw [neg_div]
        linarith
  have hreal' : ((a + r : ℤ) : ℝ) < -(R n : ℝ) :=
    (div_lt_div_iff_of_pos_right (ht n)).mp hreal
  exact_mod_cast hreal'

/-- Right exterior bad fractions vanish under an `o(R)` right cumulative
discrepancy bound. -/
theorem tendsto_centralRightBadFraction_of_discrepancy
    (μ : ℕ → YoungDiagram) (R S : ℕ → ℕ) (t : ℕ → ℝ)
    (ht : ∀ n, 0 < t n)
    (ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0))
    (hSt : Tendsto (fun n => (S n : ℝ) / t n) atTop (𝓝 2))
    (B : ℕ → ℝ) (r : ℤ) (κ : ℝ) (hκ : 0 < κ)
    (hRcard : ∀ᶠ n in atTop, S n ≤ (μ n).card)
    (hB : ∀ᶠ n in atTop, |mayaCumulativeDiscrepancy (μ n) (S n : ℤ)| ≤ B n)
    (hB0 : Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * B n) atTop (𝓝 0)) :
    Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * ∑ a ∈ centralSample (R n),
      if 2 + κ < (a : ℝ) / t n ∧ eta (μ n) (a + r) = 1
      then (1 : ℝ) else 0) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [] with n
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro a ha
    split_ifs <;> norm_num
  · filter_upwards [eventually_rightExterior_cutoff S t ht ht0 hSt r κ hκ (by linarith : (2 : ℝ) < 2 + κ),
      hRcard, hB] with n hn hnR hnB
    exact centralRightBadFraction_le (μ n) (R n) (S n) (t n) r κ (B n) hnR hnB
      (fun a _ hbad => hn a hbad.1)
  · exact hB0

/-- Left exterior bad fractions vanish under an `o(R)` left cumulative
discrepancy bound. -/
theorem tendsto_centralLeftBadFraction_of_discrepancy
    (μ : ℕ → YoungDiagram) (R S : ℕ → ℕ) (t : ℕ → ℝ)
    (ht : ∀ n, 0 < t n)
    (ht0 : Tendsto (fun n => (1 : ℝ) / t n) atTop (𝓝 0))
    (hSt : Tendsto (fun n => (S n : ℝ) / t n) atTop (𝓝 2))
    (B : ℕ → ℝ) (r : ℤ) (κ : ℝ) (hκ : 0 < κ)
    (hB : ∀ᶠ n in atTop, |mayaCumulativeDiscrepancy (μ n) (-(S n : ℤ))| ≤ B n)
    (hB0 : Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * B n) atTop (𝓝 0)) :
    Tendsto (fun n => ((2 * (R n : ℝ))⁻¹) * ∑ a ∈ centralSample (R n),
      if (a : ℝ) / t n < -2 - κ ∧ eta (μ n) (a + r) = 0
      then (1 : ℝ) else 0) atTop (𝓝 0) := by
  apply squeeze_zero'
  · filter_upwards [] with n
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro a ha
    split_ifs <;> norm_num
  · filter_upwards [eventually_leftExterior_cutoff S t ht ht0 hSt r κ hκ (by linarith : (2 : ℝ) < 2 + κ),
      hB] with n hn hnB
    exact centralLeftBadFraction_le (μ n) (R n) (S n) (t n) r κ (B n) hnB
      (fun a _ hbad => hn a hbad.1)
  · exact hB0

end LargestTypicalDegrees
