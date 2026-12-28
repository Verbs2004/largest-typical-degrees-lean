/-
Finite base-four endpoint shells and their scale/cardinality bounds.
-/
import EdgeProfileSum

open scoped BigOperators Topology Real
open Finset Filter

namespace LargestTypicalDegrees.PoissonMean

/-- Sites of the interval in the radius-`2r` endpoint window. -/
noncomputable def edgeShellA (a : ℤ) (h : ℕ) (e : ℤ) (r : ℕ) : Finset ℤ :=
  (Finset.Ico a (a + (h : ℤ))).filter (fun i =>
    |(i : ℝ) - (e : ℝ)| < 2 * (r : ℝ))

/-- Ambient sites in the same endpoint window. -/
noncomputable def edgeShellB (J : Finset ℤ) (e : ℤ) (r : ℕ) : Finset ℤ :=
  J.filter (fun j => |(j : ℝ) - (e : ℝ)| < 2 * (r : ℝ))

lemma card_edgeShellA_le_window (a : ℤ) (h : ℕ) (e : ℤ) (r : ℕ) :
    (edgeShellA a h e r).card ≤ 4 * r := by
  let W := Finset.Ico (e - 2 * (r : ℤ)) (e + 2 * (r : ℤ))
  have hsub : edgeShellA a h e r ⊆ W := by
    intro i hi
    have hb := (Finset.mem_filter.mp hi).2
    rw [abs_lt] at hb
    apply Finset.mem_Ico.mpr
    have hleft : -(2 * (r : ℤ)) < i - e := by exact_mod_cast hb.1
    have hright : i - e < 2 * (r : ℤ) := by exact_mod_cast hb.2
    constructor <;> omega
  calc
    (edgeShellA a h e r).card ≤ W.card := Finset.card_le_card hsub
    _ = 4 * r := by
      dsimp [W]
      rw [Int.card_Ico]
      have heq : e + 2 * (r : ℤ) - (e - 2 * (r : ℤ)) = ((4 * r : ℕ) : ℤ) := by
        push_cast
        ring
      rw [heq, Int.toNat_natCast]

lemma card_edgeShellA_le_interval (a : ℤ) (h : ℕ) (e : ℤ) (r : ℕ) :
    (edgeShellA a h e r).card ≤ h := by
  apply (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
  rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]

lemma card_edgeShellA_le_min (a : ℤ) (h : ℕ) (e : ℤ) (r : ℕ) :
    (edgeShellA a h e r).card ≤ min h (4 * r) :=
  le_min (card_edgeShellA_le_interval a h e r) (card_edgeShellA_le_window a h e r)

lemma card_edgeShellB_le_window (J : Finset ℤ) (e : ℤ) (r : ℕ) :
    (edgeShellB J e r).card ≤ 4 * r := by
  let W := Finset.Ico (e - 2 * (r : ℤ)) (e + 2 * (r : ℤ))
  have hsub : edgeShellB J e r ⊆ W := by
    intro j hj
    have hb := (Finset.mem_filter.mp hj).2
    rw [abs_lt] at hb
    apply Finset.mem_Ico.mpr
    have hleft : -(2 * (r : ℤ)) < j - e := by exact_mod_cast hb.1
    have hright : j - e < 2 * (r : ℤ) := by exact_mod_cast hb.2
    constructor <;> omega
  calc
    (edgeShellB J e r).card ≤ W.card := Finset.card_le_card hsub
    _ = 4 * r := by
      dsimp [W]
      rw [Int.card_Ico]
      have heq : e + 2 * (r : ℤ) - (e - 2 * (r : ℤ)) = ((4 * r : ℕ) : ℤ) := by
        push_cast
        ring
      rw [heq, Int.toNat_natCast]

lemma mem_edgeShellA {a e i : ℤ} {h r : ℕ} (hi : i ∈ edgeShellA a h e r) :
    i ∈ Finset.Ico a (a + (h : ℤ)) ∧ |(i : ℝ) - (e : ℝ)| < 2 * (r : ℝ) :=
  Finset.mem_filter.mp hi

lemma mem_edgeShellB {J : Finset ℤ} {e j : ℤ} {r : ℕ} (hj : j ∈ edgeShellB J e r) :
    j ∈ J ∧ |(j : ℝ) - (e : ℝ)| < 2 * (r : ℝ) :=
  Finset.mem_filter.mp hj

/-- The edge scale is 1-Lipschitz for the real site distance. -/
lemma edgeDistance_near {a t r : ℝ} {e m : ℤ}
    (hr : 0 ≤ r) (hm : |(m : ℝ) - (e : ℝ)| ≤ r) :
    edgeDistance a t m ≤ edgeDistance a t e + r ∧
      edgeDistance a t e ≤ edgeDistance a t m + r := by
  let δ : ℤ → ℝ := fun z => abs (abs (z : ℝ) - 2 * t)
  have h₁ : |abs (m : ℝ) - abs (e : ℝ)| ≤ |(m : ℝ) - (e : ℝ)| :=
    abs_abs_sub_abs_le_abs_sub _ _
  have h₂ : |δ m - δ e| ≤ |((abs (m : ℝ) - 2 * t) - (abs (e : ℝ) - 2 * t))| :=
    abs_abs_sub_abs_le_abs_sub _ _
  have heq : ((abs (m : ℝ) - 2 * t) - (abs (e : ℝ) - 2 * t)) =
      abs (m : ℝ) - abs (e : ℝ) := by ring
  rw [heq] at h₂
  have hδ : |δ m - δ e| ≤ r := h₂.trans (h₁.trans hm)
  have hb := abs_le.mp hδ
  dsimp [edgeDistance]
  change a + δ m ≤ a + δ e + r ∧ a + δ e ≤ a + δ m + r
  constructor <;> linarith

lemma edgeDistance_le_seven_mul {a t : ℝ} {e m : ℤ} {r : ℕ}
    (hu : a ≤ (r : ℝ)) (he : abs (abs (e : ℝ) - 2 * t) ≤ 4 * (r : ℝ))
    (hm : |(m : ℝ) - (e : ℝ)| < 2 * (r : ℝ)) :
    edgeDistance a t m ≤ 7 * (r : ℝ) := by
  have hn := (edgeDistance_near (a := a) (t := t) (r := 2 * (r : ℝ))
    (by positivity) hm.le).1
  have hraw : abs (abs (m : ℝ) - 2 * t) ≤ 6 * (r : ℝ) := by
    have h₁ : |abs (m : ℝ) - abs (e : ℝ)| ≤ |(m : ℝ) - (e : ℝ)| :=
      abs_abs_sub_abs_le_abs_sub _ _
    have h₂ : |abs (abs (m : ℝ) - 2 * t) - abs (abs (e : ℝ) - 2 * t)| ≤
        |(abs (m : ℝ) - abs (e : ℝ))| := by
      have h := abs_abs_sub_abs_le_abs_sub
        (abs (m : ℝ) - 2 * t) (abs (e : ℝ) - 2 * t)
      have heq : (abs (m : ℝ) - 2 * t) - (abs (e : ℝ) - 2 * t) =
          abs (m : ℝ) - abs (e : ℝ) := by ring
      rw [heq] at h
      exact h
    have hb := abs_le.mp (h₂.trans (h₁.trans hm.le))
    linarith
  dsimp [edgeDistance]
  linarith

end LargestTypicalDegrees.PoissonMean
