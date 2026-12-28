import ArcsineWindowStrict

/-!
# Exceptional residual count for unit-discrepancy configurations

Nonzero integer residuals occur only at integral window masses in `(0,h)`.
Strict decrease of the actual arcsine window means makes these sites distinct,
giving the `O(h)` count and `O(log J)` weighted residual estimates.
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

/-- Finite exceptional-residual bound for a strictly ordered interior mass. -/
theorem sum_roundingResidual_le_two_mul_of_strictAntiOn
    (A : Finset ℤ) (N : ℤ → ℤ) (m : ℤ → ℝ) (h : ℕ)
    (hunit : ∀ a ∈ A, |(N a : ℝ) - m a| ≤ 1)
    (hvac : ∀ a ∈ A, m a = 0 ∨ m a = (h : ℝ) → roundingResidual (N a) (m a) = 0)
    (hm0 : ∀ a ∈ A, 0 ≤ m a) (hmh : ∀ a ∈ A, m a ≤ (h : ℝ))
    (hm : StrictAntiOn m {a : ℤ | 0 < m a ∧ m a < (h : ℝ)}) :
    (∑ a ∈ A, roundingResidual (N a) (m a)) ≤ 2 * (h : ℝ) := by
  classical
  let E : Finset ℤ := A.filter fun a => roundingResidual (N a) (m a) ≠ 0
  have hinterior {a : ℤ} (ha : a ∈ E) :
      0 < m a ∧ m a < (h : ℝ) ∧ m a = (⌊m a⌋ : ℝ) := by
    have haA := (Finset.mem_filter.mp ha).1
    have hr := (Finset.mem_filter.mp ha).2
    have hi := integer_and_eq_left_of_roundingResidual_ne_zero (hunit a haA) hr
    have hne0 : m a ≠ 0 := by
      intro hz
      exact hr (hvac a haA (Or.inl hz))
    have hneh : m a ≠ (h : ℝ) := by
      intro hz
      exact hr (hvac a haA (Or.inr hz))
    have hlo : 0 < m a := lt_of_le_of_ne (hm0 a haA) (Ne.symm hne0)
    have hhi : m a < (h : ℝ) := lt_of_le_of_ne (hmh a haA) hneh
    exact ⟨hlo, hhi, hi.1⟩
  have hmap : Set.MapsTo (fun a : ℤ => ⌊m a⌋) (↑E : Set ℤ)
      (↑(Finset.Ioo (0 : ℤ) (h : ℤ)) : Set ℤ) := by
    intro a ha
    have hi := hinterior ha
    have hk0 : (0 : ℝ) < (⌊m a⌋ : ℝ) := by rw [← hi.2.2]; exact hi.1
    have hkh : (⌊m a⌋ : ℝ) < (h : ℝ) := by rw [← hi.2.2]; exact hi.2.1
    exact Finset.mem_Ioo.mpr ⟨by exact_mod_cast hk0, by exact_mod_cast hkh⟩
  have hinj : Set.InjOn (fun a : ℤ => ⌊m a⌋) (↑E : Set ℤ) := by
    intro a ha b hb hab
    have hia := hinterior ha
    have hib := hinterior hb
    have hmab : m a = m b := by
      calc
        m a = (⌊m a⌋ : ℝ) := hia.2.2
        _ = (⌊m b⌋ : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) hab
        _ = m b := hib.2.2.symm
    exact hm.injOn (s := {a : ℤ | 0 < m a ∧ m a < (h : ℝ)})
      ⟨hia.1, hia.2.1⟩ ⟨hib.1, hib.2.1⟩ hmab
  have hcard : E.card ≤ h := by
    have hc := Finset.card_le_card_of_injOn (fun a : ℤ => ⌊m a⌋) hmap hinj
    rw [Int.card_Ioo] at hc
    simp only [sub_zero] at hc
    omega
  rw [← Finset.sum_filter_ne_zero A]
  change (∑ a ∈ E, roundingResidual (N a) (m a)) ≤ _
  calc
    _ ≤ E.card • (2 : ℝ) := by
      apply Finset.sum_le_card_nsmul
      intro a ha
      have haA := (Finset.mem_filter.mp ha).1
      exact roundingResidual_le_two_of_abs_sub_le_one (hunit a haA)
    _ = 2 * (E.card : ℝ) := by rw [nsmul_eq_mul]; ring
    _ ≤ 2 * (h : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact_mod_cast hcard

/-- Finite support of the integer residual follows from finite support of the
real discrepancy and reference quadratic. -/
theorem hasFiniteSupport_roundingResidual_of_discrepancy
    (m X : ℤ → ℝ) (N : ℤ → ℤ)
    (hXN : ∀ a, ((N a : ℝ) - m a) = X a)
    (hX : Function.HasFiniteSupport X)
    (hq : Function.HasFiniteSupport (fun a => roundingQ (m a))) :
    Function.HasFiniteSupport (fun a => roundingResidual (N a) (m a)) := by
  apply Set.Finite.subset (hX.union hq)
  intro a ha
  by_cases hmem : a ∈ Function.support X ∪ Function.support (fun a => roundingQ (m a))
  · exact hmem
  · exfalso
    apply ha
    have hXa : X a = 0 := by
      by_contra hne
      exact hmem (Or.inl hne)
    have hqa : roundingQ (m a) = 0 := by
      by_contra hne
      exact hmem (Or.inr hne)
    have hid := integer_discrepancy (N a) (m a)
    rw [hXN a, hXa, hqa] at hid
    change roundingResidual (N a) (m a) = 0
    linarith

/-- Full integer-sum exceptional-residual bound. -/
theorem tsum_roundingResidual_le_two_mul_of_strictAntiOn
    (N : ℤ → ℤ) (m : ℤ → ℝ) (h : ℕ)
    (hR : Function.HasFiniteSupport (fun a => roundingResidual (N a) (m a)))
    (hunit : ∀ a, |(N a : ℝ) - m a| ≤ 1)
    (hvac : ∀ a, m a = 0 ∨ m a = (h : ℝ) → roundingResidual (N a) (m a) = 0)
    (hm0 : ∀ a, 0 ≤ m a) (hmh : ∀ a, m a ≤ (h : ℝ))
    (hm : StrictAntiOn m {a : ℤ | 0 < m a ∧ m a < (h : ℝ)}) :
    (∑' a : ℤ, roundingResidual (N a) (m a)) ≤ 2 * (h : ℝ) := by
  classical
  let A : Finset ℤ := hR.toFinset
  rw [tsum_eq_sum (s := A) (fun a ha => by
    have hna : a ∉ Function.support (fun a => roundingResidual (N a) (m a)) := by
      intro hmem
      apply ha
      change a ∈ hR.toFinset
      exact (Set.Finite.mem_toFinset hR).2 hmem
    exact not_not.mp hna)]
  exact sum_roundingResidual_le_two_mul_of_strictAntiOn A N m h
    (fun a _ => hunit a) (fun a _ => hvac a) (fun a _ => hm0 a) (fun a _ => hmh a) hm

/-- The actual arcsine residual bound, with only the configuration's unit
interval discrepancy and vacuum-residual properties as inputs. -/
theorem tsum_arcsine_roundingResidual_le_two_mul
    {t : ℝ} (ht : 0 < t) {h : ℕ} (hh : 0 < h)
    (I : Finset ℤ) (x : ℤ → ℝ) (hx : ∀ i ∉ I, x i = 0) (N : ℤ → ℤ)
    (hXN : ∀ a, ((N a : ℝ) - arcsineWindowMean t h a) = intervalSum x a h)
    (hunit : ∀ a, |(N a : ℝ) - arcsineWindowMean t h a| ≤ 1)
    (hvac : ∀ a, arcsineWindowMean t h a = 0 ∨ arcsineWindowMean t h a = (h : ℝ) →
      roundingResidual (N a) (arcsineWindowMean t h a) = 0) :
    (∑' a : ℤ, roundingResidual (N a) (arcsineWindowMean t h a)) ≤ 2 * (h : ℝ) := by
  have hX := hasFiniteSupport_intervalSum I x hx h
  have hq := hasFiniteSupport_roundingQ_arcsineWindowMean ht h
  have hR := hasFiniteSupport_roundingResidual_of_discrepancy
    (arcsineWindowMean t h) (intervalSum x · h) N hXN hX hq
  exact tsum_roundingResidual_le_two_mul_of_strictAntiOn N (arcsineWindowMean t h) h
    hR hunit hvac (arcsineWindowMean_nonneg t h) (arcsineWindowMean_le t h)
    (strictAntiOn_arcsineWindowMean ht hh)

/-- The weighted sum of `h` against the hook coefficients is logarithmic. -/
theorem sum_Icc_hookCoeff_mul_cast_le {J : ℕ} (hJ : 1 ≤ J) :
    (∑ h ∈ Finset.Icc 2 J, hookCoeff h * (h : ℝ)) ≤
      2 * (1 + Real.log (J : ℝ)) := by
  have hmain : (∑ h ∈ Finset.Icc 2 J, hookCoeff h * (h : ℝ)) ≤
      ∑ h ∈ Finset.Icc 2 J, (2 : ℝ) / (h : ℝ) := by
    apply Finset.sum_le_sum
    intro h hh
    have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh).1
    have hhR : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
    have hhpos : (0 : ℝ) < (h : ℝ) := by linarith
    calc
      hookCoeff h * (h : ℝ) ≤ (2 / (h : ℝ) ^ 2) * (h : ℝ) :=
        mul_le_mul_of_nonneg_right (hookCoeff_le_two_div_sq h) hhpos.le
      _ = 2 / (h : ℝ) := by field_simp
  calc
    _ ≤ ∑ h ∈ Finset.Icc 2 J, (2 : ℝ) / (h : ℝ) := hmain
    _ = 2 * ∑ h ∈ Finset.Icc 2 J, 1 / (h : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ ≤ 2 * ∑ h ∈ Finset.Icc 1 J, 1 / (h : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro h hh
        simp only [Finset.mem_Icc] at hh ⊢
        omega
      · intro h _ _
        positivity
    _ = 2 * (harmonic J : ℝ) := by rw [sum_Icc_inv_eq_harmonic]
    _ ≤ 2 * (1 + Real.log (J : ℝ)) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log J) (by norm_num)

/-- **Logarithmic weighted residual estimate for the actual arcsine
profile.** -/
theorem weighted_arcsine_roundingResidual_le_four_log
    {t : ℝ} (ht : 0 < t) {J : ℕ} (hJ : 1 ≤ J)
    (I : Finset ℤ) (x : ℤ → ℝ) (hx : ∀ i ∉ I, x i = 0) (N : ℕ → ℤ → ℤ)
    (hXN : ∀ h a, ((N h a : ℝ) - arcsineWindowMean t h a) = intervalSum x a h)
    (hunit : ∀ h a, |(N h a : ℝ) - arcsineWindowMean t h a| ≤ 1)
    (hvac : ∀ h a, arcsineWindowMean t h a = 0 ∨ arcsineWindowMean t h a = (h : ℝ) →
      roundingResidual (N h a) (arcsineWindowMean t h a) = 0) :
    (∑ h ∈ Finset.Icc 2 J, hookCoeff h *
      (∑' a : ℤ, roundingResidual (N h a) (arcsineWindowMean t h a))) ≤
      4 * (1 + Real.log (J : ℝ)) := by
  have hper (h : ℕ) (hh : h ∈ Finset.Icc 2 J) :
      hookCoeff h * (∑' a : ℤ, roundingResidual (N h a) (arcsineWindowMean t h a)) ≤
        hookCoeff h * (2 * (h : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (hookCoeff_nonneg_all h)
    exact tsum_arcsine_roundingResidual_le_two_mul ht (by
      have : 2 ≤ h := (Finset.mem_Icc.mp hh).1
      omega) I x hx (N h) (hXN h) (hunit h) (hvac h)
  calc
    _ ≤ ∑ h ∈ Finset.Icc 2 J, hookCoeff h * (2 * (h : ℝ)) := by
      exact Finset.sum_le_sum hper
    _ = 2 * ∑ h ∈ Finset.Icc 2 J, hookCoeff h * (h : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ ≤ 2 * (2 * (1 + Real.log (J : ℝ))) :=
      mul_le_mul_of_nonneg_left (sum_Icc_hookCoeff_mul_cast_le hJ) (by norm_num)
    _ = 4 * (1 + Real.log (J : ℝ)) := by ring

end LargestTypicalDegrees
