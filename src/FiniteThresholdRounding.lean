import ArcsineQuarterScale

/-!
# Exact finite single-threshold rounding

This module contains the order-statistic part of the paper's rounding rule.
It is entirely finite and does not assume anything about the reference
profile.  Lexicographic sorting by fractional part and then by site makes the
tie rule explicit: larger sites are incremented first.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees

/-- The descending order key used for threshold rounding.  The second
coordinate implements the paper's tie break in favour of the larger site. -/
noncomputable def roundingKey (P : ℤ → ℝ) (j : ℤ) : Lex (ℝ × ℤ) :=
  toLex (Int.fract (P j), j)

/-- A finite set has a selection of any prescribed cardinality which rounds
up all fractional parts above a threshold and resolves ties by a site cutoff.
The selected sites are precisely the `k` largest lexicographic rounding keys. -/
theorem exists_singleThresholdSelection
    (P : ℤ → ℝ) (B : Finset ℤ) {k : ℕ} (hk : k ≤ B.card) :
    ∃ (S : Finset ℤ) (τ : ℝ) (cutoff : ℤ),
      S.card = k ∧ 0 ≤ τ ∧ τ ≤ 1 ∧
      ∀ j, j ∈ S ↔ j ∈ B ∧
        (τ < Int.fract (P j) ∨ (τ = Int.fract (P j) ∧ cutoff ≤ j)) := by
  classical
  let key : ℤ → Lex (ℝ × ℤ) := roundingKey P
  let r : ℤ → ℤ → Prop := fun a b => key b ≤ key a
  have key_inj : Function.Injective key := by
    intro a b hab
    have H := congrArg (fun q : Lex (ℝ × ℤ) => (ofLex q).2) hab
    exact H
  letI : IsTrans ℤ r := ⟨fun _ _ _ hab hbc => le_trans hbc hab⟩
  letI : Std.Antisymm r := ⟨fun {a b} hab hba =>
    key_inj (le_antisymm hba hab)⟩
  letI : Std.Total r := ⟨fun a b => le_total (key b) (key a)⟩
  let L : List ℤ := B.sort r
  let S : Finset ℤ := (L.take k).toFinset
  have hlen : L.length = B.card := by
    dsimp [L]
    exact Finset.length_sort _
  have hnodup : L.Nodup := by
    dsimp [L]
    exact Finset.sort_nodup _ _
  have hmemL {j : ℤ} (hj : j ∈ B) : j ∈ L := by
    dsimp [L]
    exact (Finset.mem_sort _).2 hj
  have hmemS {j : ℤ} (hj : j ∈ B) : j ∈ S ↔ L.idxOf j < k := by
    change j ∈ (L.take k).toFinset ↔ _
    rw [List.mem_toFinset, List.mem_take_iff_idxOf_lt (hmemL hj)]
  have hcard : S.card = k := by
    change (L.take k).toFinset.card = k
    rw [List.toFinset_card_of_nodup hnodup.take, List.length_take,
      hlen, min_eq_left hk]
  by_cases hk0 : k = 0
  · refine ⟨S, 1, 0, hcard, by norm_num, by norm_num, ?_⟩
    intro j
    have hjS : j ∉ S := by
      simp [S, hk0]
    simp only [hjS, false_iff]
    rintro ⟨hjB, hlt | heq⟩
    · linarith [Int.fract_lt_one (P j)]
    · linarith [Int.fract_lt_one (P j)]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hklen : k - 1 < L.length := by omega
    let a : ℤ := L.get ⟨k - 1, hklen⟩
    have haB : a ∈ B := by
      apply (Finset.mem_sort r).1
      exact List.get_mem _ _
    have haidx : L.idxOf a = k - 1 := by
      dsimp [a]
      exact List.get_idxOf hnodup _
    have haS : a ∈ S := (hmemS haB).2 (by omega)
    have hcmp_selected {j : ℤ} (hjB : j ∈ B) (hjS : j ∈ S) : key a ≤ key j := by
      have hjidx : L.idxOf j < k := (hmemS hjB).1 hjS
      have hle : (⟨L.idxOf j, (List.idxOf_lt_length_iff).2 (hmemL hjB)⟩ : Fin L.length) ≤
          ⟨k - 1, hklen⟩ := by
        exact_mod_cast (show L.idxOf j ≤ k - 1 by omega)
      have hp : List.Pairwise r L := by
        dsimp [L]
        exact Finset.pairwise_sort B r
      have H := hp.rel_get_of_le hle
      have hgeta : L.get ⟨k - 1, hklen⟩ = a := rfl
      have hgetj : L.get ⟨L.idxOf j, (List.idxOf_lt_length_iff).2 (hmemL hjB)⟩ = j :=
        List.idxOf_get _
      rw [hgeta, hgetj] at H
      exact H
    have hcmp_unselected {j : ℤ} (hjB : j ∈ B) (hjS : j ∉ S) : key j ≤ key a := by
      have hjidx : k ≤ L.idxOf j := by
        by_contra! hlt
        exact hjS ((hmemS hjB).2 hlt)
      have hle : (⟨L.idxOf j, (List.idxOf_lt_length_iff).2 (hmemL hjB)⟩ : Fin L.length) ≥
          ⟨k - 1, hklen⟩ := by
        exact_mod_cast (show k - 1 ≤ L.idxOf j by omega)
      have hp : List.Pairwise r L := by
        dsimp [L]
        exact Finset.pairwise_sort B r
      have H := hp.rel_get_of_le hle
      have hgeta : L.get ⟨k - 1, hklen⟩ = a := rfl
      have hgetj : L.get ⟨L.idxOf j, (List.idxOf_lt_length_iff).2 (hmemL hjB)⟩ = j :=
        List.idxOf_get _
      rw [hgetj, hgeta] at H
      exact H
    refine ⟨S, Int.fract (P a), a, hcard, Int.fract_nonneg _,
      (Int.fract_lt_one _).le, ?_⟩
    intro j
    constructor
    · intro hjS
      have hjB : j ∈ B := by
        apply (Finset.mem_sort r).1
        exact List.mem_of_mem_take (List.mem_toFinset.1 hjS)
      refine ⟨hjB, ?_⟩
      have H := (Prod.Lex.le_iff).1 (hcmp_selected hjB hjS)
      exact H
    · rintro ⟨hjB, hrule⟩
      by_contra hjS
      have H := (Prod.Lex.le_iff).1 (hcmp_unselected hjB hjS)
      rcases H with hlt | ⟨heq, hja⟩
      · dsimp [key, roundingKey] at hrule hlt
        rcases hrule with hbad | hbad
        · linarith
        · linarith
      · dsimp [key, roundingKey] at hrule hja heq
        rcases hrule with hbad | ⟨hτ, haj⟩
        · linarith
        · have hje : j = a := le_antisymm hja haj
          subst j
          exact hjS haS

/-- The witnesses of the single-threshold selection rule, bundled for later
use by the position and Maya constructions. -/
structure SingleThresholdSelection (P : ℤ → ℝ) (B : Finset ℤ) (k : ℕ) where
  increments : Finset ℤ
  threshold : ℝ
  cutoff : ℤ
  card_increments : increments.card = k
  threshold_nonneg : 0 ≤ threshold
  threshold_le_one : threshold ≤ 1
  mem_increments_iff : ∀ j, j ∈ increments ↔ j ∈ B ∧
    (threshold < Int.fract (P j) ∨
      (threshold = Int.fract (P j) ∧ cutoff ≤ j))

/-- Choose the canonical lexicographic threshold selection. -/
noncomputable def chooseThresholdSelection
    (P : ℤ → ℝ) (B : Finset ℤ) {k : ℕ} (hk : k ≤ B.card) :
    SingleThresholdSelection P B k :=
  let h := exists_singleThresholdSelection P B hk
  { increments := Classical.choose h
    threshold := Classical.choose (Classical.choose_spec h)
    cutoff := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    card_increments := (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec h))).1
    threshold_nonneg := (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec h))).2.1
    threshold_le_one := (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec h))).2.2.1
    mem_increments_iff := (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec h))).2.2.2 }

end LargestTypicalDegrees
