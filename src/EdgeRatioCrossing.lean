/-
Logarithmic crossing sum for the ratio part of the BOO-kernel majorant.
-/
import EdgeRatioShell2
import IntervalCrossing

set_option maxHeartbeats 800000

open scoped BigOperators Topology Real
open Finset Filter

namespace LargestTypicalDegrees.PoissonMean

open LargestTypicalDegrees.Concentration

lemma intCast_natAbs_eq_abs (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  have h : ((z.natAbs : ℤ) : ℝ) = ((|z| : ℤ) : ℝ) := by
    exact_mod_cast Int.natCast_natAbs z
  rw [Int.cast_abs] at h
  exact h

lemma intCast_natAbs_of_nonpos {z : ℤ} (hz : z ≤ 0) :
    (z.natAbs : ℝ) = -(z : ℝ) := by
  rw [intCast_natAbs_eq_abs, abs_of_nonpos (by exact_mod_cast hz)]

lemma intCast_natAbs_sq (z : ℤ) : (z.natAbs : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
  rw [intCast_natAbs_eq_abs, sq_abs]

/-- The actual ratio weight, indexed by the integer distance. -/
noncomputable def edgeRatioWeight (a t : ℝ) (p : ℤ × ℤ) : ℝ :=
  (Real.sqrt (edgeDistance a t p.1 / edgeDistance a t p.2) +
    Real.sqrt (edgeDistance a t p.2 / edgeDistance a t p.1)) /
    (((p.1 - p.2).natAbs : ℝ) ^ 2)

/-- Shell weight, active only when the distance is at least `r`. -/
noncomputable def edgeRatioTermGE (a t : ℝ) (r : ℕ) (p : ℤ × ℤ) : ℝ :=
  if r ≤ (p.1 - p.2).natAbs then edgeRatioTerm a t r p.1 p.2 else 0

lemma edgeRatioWeight_le_termGE_of_le {a t : ℝ} {r : ℕ} (p : ℤ × ℤ)
    (hrpos : 0 < r) (hr : r ≤ (p.1 - p.2).natAbs) :
    edgeRatioWeight a t p ≤ edgeRatioTermGE a t r p := by
  unfold edgeRatioWeight edgeRatioTermGE
  rw [if_pos hr, intCast_natAbs_sq]
  unfold edgeRatioTerm
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
  have hrle : ((r : ℝ) ^ 2) ≤ (((p.1 - p.2 : ℤ) : ℝ) ^ 2) := by
    rw [← intCast_natAbs_sq]
    apply (sq_le_sq₀ (by positivity) (by positivity)).2
    exact_mod_cast hr
  exact div_le_div_of_nonneg_left
    (show 0 ≤ Real.sqrt (edgeDistance a t p.1 / edgeDistance a t p.2) +
      Real.sqrt (edgeDistance a t p.2 / edgeDistance a t p.1) by positivity)
    (sq_pos_of_pos hrR) hrle

lemma edgeRatioTermGE_nonneg {a t : ℝ} (ha : 1 ≤ a) (r : ℕ) (p : ℤ × ℤ) :
    0 ≤ edgeRatioTermGE a t r p := by
  unfold edgeRatioTermGE
  split_ifs with h
  · unfold edgeRatioTerm
    positivity
  · exact le_rfl

lemma edgeRatioTermGE_le_term {a t : ℝ} (ha : 1 ≤ a) (r : ℕ) (p : ℤ × ℤ) :
    edgeRatioTermGE a t r p ≤ edgeRatioTerm a t r p.1 p.2 := by
  unfold edgeRatioTermGE
  split_ifs with h
  · exact le_rfl
  · unfold edgeRatioTerm
    positivity

/-- Endpoint and base-two shell assigned to a crossing pair. -/
noncomputable def edgeDyadicAssignment (a : ℤ) (h : ℕ) (p : ℤ × ℤ) : ℕ × ℤ :=
  (Nat.log 2 (p.1 - p.2).natAbs,
    if p.2 < a then a else a + (h : ℤ))

lemma sum_edgeRatioWeight_le_log {a t : ℝ} (ha : 1 ≤ a)
    (a₀ : ℤ) (h : ℕ) (hh : 1 ≤ h) (J : Finset ℤ) (D : ℕ)
    (hD : ∀ p ∈ crossingPairs a₀ h J,
      (p.1 - p.2).natAbs ∈ Finset.range (D + 1)) :
    (∑ p ∈ crossingPairs a₀ h J, edgeRatioWeight a t p) ≤
      3072 * (1 + Real.log ((h : ℝ) + 1)) := by
  classical
  let I := Finset.Ico a₀ (a₀ + (h : ℤ))
  let Q := (Finset.range (D + 1)) ×ˢ ({a₀, a₀ + (h : ℤ)} : Finset ℤ)
  have hmaps : ∀ p ∈ crossingPairs a₀ h J,
      edgeDyadicAssignment a₀ h p ∈ Q := by
    intro p hp
    have hn := hD p hp
    have hlog : Nat.log 2 (p.1 - p.2).natAbs ≤ D := by
      have hle := Nat.log_le_self 2 (p.1 - p.2).natAbs
      have hn' := Finset.mem_range.mp hn
      omega
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_range.mpr
      change Nat.log 2 (p.1 - p.2).natAbs < D + 1
      omega
    · by_cases hl : p.2 < a₀
      · simp [edgeDyadicAssignment, hl]
      · simp [edgeDyadicAssignment, hl]
  rw [show (∑ p ∈ crossingPairs a₀ h J, edgeRatioWeight a t p) =
      ∑ q ∈ Q, ∑ p ∈ (crossingPairs a₀ h J).filter
        (fun p => edgeDyadicAssignment a₀ h p = q), edgeRatioWeight a t p by
    symm
    exact Finset.sum_fiberwise_of_maps_to hmaps (edgeRatioWeight a t)]
  have hfiber : ∀ q ∈ Q,
      (∑ p ∈ (crossingPairs a₀ h J).filter
        (fun p => edgeDyadicAssignment a₀ h p = q), edgeRatioWeight a t p) ≤
      256 * dyadicShellWeight2 h q.1 := by
    intro q hq
    let ℓ := q.1
    let e := q.2
    let A := edgeShellA a₀ h e (2 ^ ℓ)
    let B := edgeShellB J e (2 ^ ℓ)
    have hsub : ((crossingPairs a₀ h J).filter
        (fun p => edgeDyadicAssignment a₀ h p = q)) ⊆ A ×ˢ B := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hcross := Finset.mem_filter.mp hp'.1
      have hpI := Finset.mem_product.mp hcross.1
      have hi := Finset.mem_Ico.mp hpI.1
      have hout := hcross.2
      have hnpos : 0 < (p.1 - p.2).natAbs := by
        apply Int.natAbs_pos.mpr
        intro hz
        have heq : p.1 = p.2 := sub_eq_zero.mp hz
        exact hout (heq ▸ (Finset.mem_Ico.mpr hi))
      have hpow := Nat.pow_log_le_self 2 (Nat.ne_of_gt hnpos)
      have hnext := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2)
        ((p.1 - p.2).natAbs)
      have hassign := hp'.2
      have hℓ : ℓ = Nat.log 2 (p.1 - p.2).natAbs := by
        dsimp [ℓ]
        rw [← hassign]
        rfl
      have he : e = if p.2 < a₀ then a₀ else a₀ + (h : ℤ) := by
        dsimp [e]
        rw [← hassign]
        rfl
      have hr : 2 ^ ℓ ≤ (p.1 - p.2).natAbs := by rwa [hℓ]
      have hrnext : (p.1 - p.2).natAbs < 2 * 2 ^ ℓ := by
        rw [hℓ]
        simpa [pow_succ, Nat.mul_comm] using hnext
      have hrR : ((2 ^ ℓ : ℕ) : ℝ) ≤ ((p.1 - p.2).natAbs : ℝ) := by exact_mod_cast hr
      have hrnextR : ((p.1 - p.2).natAbs : ℝ) < 2 * ((2 ^ ℓ : ℕ) : ℝ) := by
        exact_mod_cast hrnext
      have hside : p.2 < a₀ ∨ a₀ + (h : ℤ) ≤ p.2 := by
        by_cases hl : p.2 < a₀
        · exact Or.inl hl
        · by_cases hr : a₀ + (h : ℤ) ≤ p.2
          · exact Or.inr hr
          · exfalso
            apply hout
            apply Finset.mem_Ico.mpr
            constructor <;> omega
      apply Finset.mem_product.mpr
      by_cases hl : p.2 < a₀
      · have heq : e = a₀ := by simp [he, hl]
        have hn : ((p.1 - p.2).natAbs : ℝ) = (p.1 : ℝ) - (p.2 : ℝ) := by
          have hnonneg : 0 ≤ (p.1 : ℝ) - (p.2 : ℝ) := by
            apply sub_nonneg.mpr
            exact_mod_cast (show p.2 ≤ p.1 by omega)
          rw [intCast_natAbs_eq_abs]
          push_cast
          rw [abs_of_nonneg hnonneg]
        have hi0 : 0 ≤ (p.1 : ℝ) - (a₀ : ℝ) := by
          apply sub_nonneg.mpr
          exact_mod_cast (show a₀ ≤ p.1 by omega)
        have hj0 : (p.2 : ℝ) - (a₀ : ℝ) ≤ 0 := by
          apply sub_nonpos.mpr
          exact_mod_cast (show p.2 ≤ a₀ by omega)
        have hiwin : |(p.1 : ℝ) - (a₀ : ℝ)| < 2 * ((2 ^ ℓ : ℕ) : ℝ) := by
          rw [abs_of_nonneg hi0]
          have hja : 0 < (a₀ : ℝ) - (p.2 : ℝ) := by
            apply sub_pos.mpr
            exact_mod_cast (show p.2 < a₀ by omega)
          nlinarith
        have hjwin : |(p.2 : ℝ) - (a₀ : ℝ)| < 2 * ((2 ^ ℓ : ℕ) : ℝ) := by
          rw [abs_of_nonpos hj0]
          nlinarith
        constructor
        · apply Finset.mem_filter.mpr
          exact ⟨hpI.1, by simpa [heq] using hiwin⟩
        · apply Finset.mem_filter.mpr
          exact ⟨hpI.2, by simpa [heq] using hjwin⟩
      · have hrside : a₀ + (h : ℤ) ≤ p.2 := hside.resolve_left hl
        have heq : e = a₀ + (h : ℤ) := by simp [he, hl]
        have hn : ((p.1 - p.2).natAbs : ℝ) = (p.2 : ℝ) - (p.1 : ℝ) := by
          rw [intCast_natAbs_of_nonpos (by omega)]
          push_cast
          ring
        have hi0 : (p.1 : ℝ) - (a₀ + (h : ℤ) : ℝ) ≤ 0 := by
          apply sub_nonpos.mpr
          exact_mod_cast (show p.1 ≤ a₀ + (h : ℤ) by omega)
        have hj0 : 0 ≤ (p.2 : ℝ) - (a₀ + (h : ℤ) : ℝ) := by
          apply sub_nonneg.mpr
          exact_mod_cast (show a₀ + (h : ℤ) ≤ p.2 by omega)
        have hiwin : |(p.1 : ℝ) - (a₀ + (h : ℤ) : ℝ)| < 2 * ((2 ^ ℓ : ℕ) : ℝ) := by
          rw [abs_of_nonpos hi0]
          nlinarith
        have hjwin : |(p.2 : ℝ) - (a₀ + (h : ℤ) : ℝ)| < 2 * ((2 ^ ℓ : ℕ) : ℝ) := by
          rw [abs_of_nonneg hj0]
          nlinarith
        constructor
        · apply Finset.mem_filter.mpr
          exact ⟨hpI.1, by simpa [heq] using hiwin⟩
        · apply Finset.mem_filter.mpr
          exact ⟨hpI.2, by simpa [heq] using hjwin⟩
    calc
      (∑ p ∈ (crossingPairs a₀ h J).filter
          (fun p => edgeDyadicAssignment a₀ h p = q), edgeRatioWeight a t p) ≤
          ∑ p ∈ (crossingPairs a₀ h J).filter
            (fun p => edgeDyadicAssignment a₀ h p = q), edgeRatioTermGE a t (2 ^ ℓ) p := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hassign := hp'.2
        have hnpos : 0 < (p.1 - p.2).natAbs := by
          apply Int.natAbs_pos.mpr
          intro hz
          have hcross := Finset.mem_filter.mp hp'.1
          have hi := Finset.mem_Ico.mp (Finset.mem_product.mp hcross.1).1
          have heq : p.1 = p.2 := sub_eq_zero.mp hz
          exact hcross.2 (heq ▸ (Finset.mem_Ico.mpr hi))
        have hpow := Nat.pow_log_le_self 2 (Nat.ne_of_gt hnpos)
        have hℓ : ℓ = Nat.log 2 (p.1 - p.2).natAbs := by
          dsimp [ℓ]
          rw [← hassign]
          rfl
        have hr : 2 ^ ℓ ≤ (p.1 - p.2).natAbs := by rwa [hℓ]
        exact edgeRatioWeight_le_termGE_of_le p (by positivity) hr
      _ ≤ ∑ p ∈ A ×ˢ B, edgeRatioTermGE a t (2 ^ ℓ) p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro p hp hnot
        exact edgeRatioTermGE_nonneg ha _ _
      _ ≤ ∑ p ∈ A ×ˢ B, edgeRatioTerm a t (2 ^ ℓ) p.1 p.2 := by
        apply Finset.sum_le_sum
        intro p hp
        exact edgeRatioTermGE_le_term ha _ _
      _ ≤ 256 * dyadicShellWeight2 h ℓ := by
        exact Base2.sum_edgeRatioTerm_le_shell ha a₀ h J e ℓ
  calc
    (∑ q ∈ Q, ∑ p ∈ (crossingPairs a₀ h J).filter
        (fun p => edgeDyadicAssignment a₀ h p = q), edgeRatioWeight a t p) ≤
        ∑ q ∈ Q, 256 * dyadicShellWeight2 h q.1 := Finset.sum_le_sum hfiber
    _ = 2 * (256 * ∑ ℓ ∈ Finset.range (D + 1), dyadicShellWeight2 h ℓ) := by
      dsimp [Q]
      rw [Finset.sum_product]
      have hne : a₀ ≠ a₀ + (h : ℤ) := by
        intro he
        have hh0 : (h : ℤ) = 0 := by linarith
        have hh0' : h = 0 := by exact_mod_cast hh0
        omega
      have hend : ∀ ℓ : ℕ,
          (∑ e ∈ ({a₀, a₀ + (h : ℤ)} : Finset ℤ), 256 * dyadicShellWeight2 h ℓ) =
            2 * (256 * dyadicShellWeight2 h ℓ) := by
        intro ℓ
        rw [Finset.sum_pair hne]
        ring
      simp_rw [hend, ← Finset.mul_sum]
    _ ≤ 2 * (256 * (6 * (1 + Real.log ((h : ℝ) + 1)))) := by
      gcongr
      exact sum_dyadicShellWeight2_le_log hh (D + 1)
    _ = 3072 * (1 + Real.log ((h : ℝ) + 1)) := by ring

end LargestTypicalDegrees.PoissonMean
