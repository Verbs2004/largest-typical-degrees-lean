import ArcsineRoundedPartition
import PartitionYoungDiagram

/-!
# Inverse Maya construction for finite zero-charge configurations

A binary configuration which agrees with the vacuum outside a symmetric box
and has zero charge has exactly as many particles in that box as the vacuum.
Reversing the finite order enumeration gives its beta numbers.  The associated
rows construct a Young diagram whose Maya configuration is the original one.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees

/-- A finite ordinary Maya configuration on a symmetric support box. -/
structure FiniteMayaConfiguration (N : ℕ) where
  word : ℤ → ℤ
  binary : ∀ i, word i = 0 ∨ word i = 1
  vacuum_outside : ∀ i ∉ supportBox N, word i = vacuum i
  zero_charge : (∑ i ∈ supportBox N, ((word i : ℝ) - (vacuum i : ℝ))) = 0

/-- The particles of a finite configuration in its support box. -/
noncomputable def finiteMayaParticles {N : ℕ} (η : FiniteMayaConfiguration N) : Finset ℤ :=
  (supportBox N).filter (fun i => η.word i = 1)

/-- There are exactly `N` vacuum particles in the support box. -/
theorem sum_vacuum_supportBox (N : ℕ) :
    (∑ i ∈ supportBox N, vacuum i) = (N : ℤ) := by
  have hc : (vacuumSites N).card = N := by
    rw [vacuumSites_eq_image, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have hab' : (a : ℤ) = (b : ℤ) := by linarith [hab]
      exact_mod_cast hab'
  calc
    (∑ i ∈ supportBox N, vacuum i) =
        ((supportBox N).filter (fun i => i < 0)).card := by
      simp [LargestTypicalDegrees.vacuum]
    _ = (vacuumSites N).card := by rfl
    _ = N := by exact_mod_cast hc

/-- Zero charge gives the same finite particle count as the vacuum. -/
theorem finiteMayaParticles_card {N : ℕ} (η : FiniteMayaConfiguration N) :
    (finiteMayaParticles η).card = N := by
  classical
  have heta : (∑ i ∈ supportBox N, η.word i) = ((finiteMayaParticles η).card : ℤ) := by
    calc
      _ = ∑ i ∈ supportBox N, (if η.word i = 1 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        rcases η.binary i with h0 | h1
        · simp [h0]
        · simp [h1]
      _ = ((finiteMayaParticles η).card : ℤ) := by
        simp [finiteMayaParticles]
  have hc : (∑ i ∈ supportBox N, (η.word i - vacuum i)) = 0 := by
    exact_mod_cast η.zero_charge
  rw [Finset.sum_sub_distrib, heta, sum_vacuum_supportBox] at hc
  omega

/-- The beta numbers: reversed finite particle enumeration in the box, and
the vacuum tail outside it. -/
noncomputable def finiteMayaBeta {N : ℕ} (η : FiniteMayaConfiguration N) (r : ℕ) : ℤ :=
  if hr : r < N then
    (((finiteMayaParticles η).orderIsoOfFin (finiteMayaParticles_card η)
      (Fin.rev ⟨r, hr⟩)) : ℤ)
  else -(r : ℤ) - 1

theorem finiteMayaBeta_mem_particles {N : ℕ} (η : FiniteMayaConfiguration N)
    {r : ℕ} (hr : r < N) : finiteMayaBeta η r ∈ finiteMayaParticles η := by
  simp [finiteMayaBeta, hr]

theorem finiteMayaBeta_eq_vacuum {N : ℕ} (η : FiniteMayaConfiguration N)
    {r : ℕ} (hr : ¬ r < N) : finiteMayaBeta η r = -(r : ℤ) - 1 := by
  simp [finiteMayaBeta, hr]

/-- The constructed beta numbers are strictly decreasing. -/
theorem finiteMayaBeta_strictAnti {N : ℕ} (η : FiniteMayaConfiguration N) :
    StrictAnti (finiteMayaBeta η) := by
  intro r s hrs
  by_cases hr : r < N
  · by_cases hs : s < N
    · simp only [finiteMayaBeta, hr, hs, dif_pos]
      apply (finiteMayaParticles η).orderEmbOfFin (finiteMayaParticles_card η) |>.strictMono
      exact Fin.rev_strictAnti hrs
    · have hmem := finiteMayaBeta_mem_particles η hr
      have hlo : -(N : ℤ) ≤ finiteMayaBeta η r := by
        have H := (Finset.mem_filter.1 hmem).1
        exact (Finset.mem_Icc.1 H).1
      rw [finiteMayaBeta_eq_vacuum η hs]
      omega
  · have hs : ¬ s < N := by omega
    rw [finiteMayaBeta_eq_vacuum η hr, finiteMayaBeta_eq_vacuum η hs]
    omega

/-- Every finite beta number is a particle of the original configuration. -/
theorem finiteMayaBeta_word_eq_one {N : ℕ} (η : FiniteMayaConfiguration N) (r : ℕ) :
    η.word (finiteMayaBeta η r) = 1 := by
  by_cases hr : r < N
  · exact (Finset.mem_filter.1 (finiteMayaBeta_mem_particles η hr)).2
  · have hb := finiteMayaBeta_eq_vacuum η hr
    have hout : finiteMayaBeta η r ∉ supportBox N := by
      simp only [supportBox, Finset.mem_Icc, not_and_or, not_le]
      left
      rw [hb]
      omega
    rw [η.vacuum_outside _ hout, hb]
    have hneg : -(r : ℤ) - 1 < 0 := by omega
    simp [vacuum, hneg]

/-- Every particle is hit by exactly one constructed beta number. -/
theorem exists_finiteMayaBeta_eq {N : ℕ} (η : FiniteMayaConfiguration N) {i : ℤ}
    (hi : η.word i = 1) : ∃ r, finiteMayaBeta η r = i := by
  by_cases hiB : i ∈ finiteMayaParticles η
  · let x : finiteMayaParticles η := ⟨i, hiB⟩
    let k : Fin N := (finiteMayaParticles η).orderIsoOfFin
      (finiteMayaParticles_card η) |>.symm x
    let r : Fin N := Fin.rev k
    refine ⟨r, ?_⟩
    have hr : (r : ℕ) < N := r.isLt
    rw [finiteMayaBeta, dif_pos hr]
    have hfin : (⟨(r : ℕ), hr⟩ : Fin N) = r := Fin.ext rfl
    have hrev : Fin.rev r = k := by
      dsimp [r]
      exact Fin.rev_involutive k
    rw [hfin, hrev]
    have hk : (finiteMayaParticles η).orderIsoOfFin (finiteMayaParticles_card η) k = x := by
      dsimp [k]
      exact ((finiteMayaParticles η).orderIsoOfFin
        (finiteMayaParticles_card η)).apply_symm_apply x
    rw [hk]
  · have hiout : i ∉ supportBox N := by
      intro h
      exact hiB (Finset.mem_filter.2 ⟨h, hi⟩)
    have hv := η.vacuum_outside i hiout
    rw [hi] at hv
    simp only [supportBox, Finset.mem_Icc, not_and_or, not_le] at hiout
    rcases hiout with hleft | hright
    · let r : ℕ := (-i - 1).toNat
      have hr : (r : ℤ) = -i - 1 := Int.toNat_of_nonneg (by omega)
      have hrN : ¬ r < N := by
        intro hlt
        have : (r : ℤ) < (N : ℤ) := by exact_mod_cast hlt
        omega
      refine ⟨r, ?_⟩
      rw [finiteMayaBeta_eq_vacuum η hrN, hr]
      ring
    · have hi0 : ¬ i < 0 := by omega
      simp [vacuum, hi0] at hv

/-- The beta image is precisely the original particle set. -/
theorem exists_finiteMayaBeta_iff_word_eq_one {N : ℕ} (η : FiniteMayaConfiguration N)
    (i : ℤ) : (∃ r, finiteMayaBeta η r = i) ↔ η.word i = 1 := by
  constructor
  · rintro ⟨r, rfl⟩
    exact finiteMayaBeta_word_eq_one η r
  · exact exists_finiteMayaBeta_eq η

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- The integer row candidate `beta_r + r + 1`. -/
noncomputable def finiteMayaQ {N : ℕ} (η : FiniteMayaConfiguration N) (r : ℕ) : ℤ :=
  finiteMayaBeta η r + (r : ℤ) + 1

/-- The row candidates are nonincreasing. -/
theorem finiteMayaQ_anti {N : ℕ} (η : FiniteMayaConfiguration N) {r s : ℕ}
    (hrs : r ≤ s) : finiteMayaQ η s ≤ finiteMayaQ η r := by
  induction s with
  | zero =>
      have hr : r = 0 := by omega
      subst r
      exact le_rfl
  | succ s ih =>
      by_cases heq : r = s + 1
      · subst r
        exact le_rfl
      · have hrs' : r ≤ s := by omega
        have IH := ih hrs'
        have hb : finiteMayaBeta η (s + 1) < finiteMayaBeta η s :=
          finiteMayaBeta_strictAnti η (by omega)
        dsimp [finiteMayaQ] at IH ⊢
        omega

/-- Every finite-box row candidate is nonnegative. -/
theorem finiteMayaQ_nonneg_of_lt {N : ℕ} (η : FiniteMayaConfiguration N)
    {r : ℕ} (hr : r < N) : 0 ≤ finiteMayaQ η r := by
  let last : ℕ := N - 1
  have hlast : last < N := by dsimp [last]; omega
  have hm := finiteMayaBeta_mem_particles η hlast
  have hlo : -(N : ℤ) ≤ finiteMayaBeta η last := by
    have H := (Finset.mem_filter.1 hm).1
    exact (Finset.mem_Icc.1 H).1
  have hlastcast : (last : ℤ) + 1 = (N : ℤ) := by
    dsimp [last]
    push_cast
    omega
  have hqLast : 0 ≤ finiteMayaQ η last := by
    dsimp [finiteMayaQ]
    omega
  exact hqLast.trans (finiteMayaQ_anti η (show r ≤ last by dsimp [last]; omega))

/-- The finite list of row lengths. -/
noncomputable def finiteMayaRows {N : ℕ} (η : FiniteMayaConfiguration N) : List ℕ :=
  List.ofFn (fun r : Fin N => (finiteMayaQ η r).toNat)

/-- The row list is weakly decreasing. -/
theorem finiteMayaRows_sorted {N : ℕ} (η : FiniteMayaConfiguration N) :
    (finiteMayaRows η).SortedGE := by
  rw [List.sortedGE_iff_getElem_ge_getElem_of_le]
  intro i j hi hj hji
  have hiN : i < N := by simpa [finiteMayaRows] using hi
  have hjN : j < N := by simpa [finiteMayaRows] using hj
  have H := Int.toNat_le_toNat (finiteMayaQ_anti η hji)
  simpa [finiteMayaRows, Fin.cast_mk] using H

/-- Row lengths of `ofRowLens`, including zero and out-of-range rows. -/
theorem rowLen_ofRowLens_getD {w : List ℕ} {hw : w.SortedGE} (r : ℕ) :
    (YoungDiagram.ofRowLens w hw).rowLen r = w.getD r 0 := by
  have hc (c : ℕ) : c < (YoungDiagram.ofRowLens w hw).rowLen r ↔ c < w.getD r 0 := by
    rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_ofRowLens]
    by_cases hr : r < w.length
    · simp [hr, List.getD_eq_getElem w 0 hr]
    · have hr' : w.length ≤ r := by omega
      simp [hr, List.getD_eq_default w 0 hr']
  apply Nat.le_antisymm
  · by_contra! h
    exact (lt_irrefl _ ((hc (w.getD r 0)).1 h))
  · by_contra! h
    exact (lt_irrefl _ ((hc ((YoungDiagram.ofRowLens w hw).rowLen r)).2 h))

/-- The Young diagram associated to a finite ordinary Maya configuration. -/
noncomputable def finiteMayaDiagram {N : ℕ} (η : FiniteMayaConfiguration N) : YoungDiagram :=
  YoungDiagram.ofRowLens (finiteMayaRows η) (finiteMayaRows_sorted η)

/-- The diagram has exactly the intended beta numbers. -/
theorem beta_finiteMayaDiagram {N : ℕ} (η : FiniteMayaConfiguration N) (r : ℕ) :
    beta (finiteMayaDiagram η) r = finiteMayaBeta η r := by
  rw [beta, finiteMayaDiagram, rowLen_ofRowLens_getD]
  by_cases hr : r < N
  · have hlen : r < (finiteMayaRows η).length := by simpa [finiteMayaRows] using hr
    rw [List.getD_eq_getElem _ 0 hlen]
    have hget : (finiteMayaRows η)[r]'hlen = (finiteMayaQ η r).toNat := by
      simp [finiteMayaRows, Fin.cast_mk]
    rw [hget]
    have hq : 0 ≤ finiteMayaQ η r := finiteMayaQ_nonneg_of_lt η hr
    rw [Int.toNat_of_nonneg hq]
    dsimp [finiteMayaQ]
    ring
  · have hlen : (finiteMayaRows η).length ≤ r := by simpa [finiteMayaRows] using (show N ≤ r by omega)
    rw [List.getD_eq_default _ 0 hlen, finiteMayaBeta_eq_vacuum η hr]
    push_cast
    ring

/-- The diagram's particle predicate is the original configuration's
particle predicate. -/
theorem particle_finiteMayaDiagram_iff {N : ℕ} (η : FiniteMayaConfiguration N) (i : ℤ) :
    particle (finiteMayaDiagram η) i ↔ η.word i = 1 := by
  change (∃ r, beta (finiteMayaDiagram η) r = i) ↔ _
  simp_rw [beta_finiteMayaDiagram]
  exact exists_finiteMayaBeta_iff_word_eq_one η i

/-- The inverse-Maya identity for the constructed diagram. -/
theorem eta_finiteMayaDiagram {N : ℕ} (η : FiniteMayaConfiguration N) (i : ℤ) :
    eta (finiteMayaDiagram η) i = η.word i := by
  by_cases hp : particle (finiteMayaDiagram η) i
  · have hi : η.word i = 1 := (particle_finiteMayaDiagram_iff η i).1 hp
    rw [eta_eq_one_of_particle hp, hi]
  · have hi1 : η.word i ≠ 1 := by
      intro hi
      exact hp ((particle_finiteMayaDiagram_iff η i).2 hi)
    have hi0 : η.word i = 0 := by
      rcases η.binary i with h | h
      · exact h
      · exact (hi1 h).elim
    rw [eta_eq_zero_of_hole hp, hi0]

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- A weighted configuration sum on its defining box equals the same sum on
the constructed diagram's cardinality box. -/
theorem sum_configuration_eq_sum_diagram_cardBox {N : ℕ}
    (η : FiniteMayaConfiguration N) (w : ℤ → ℝ) :
    (∑ i ∈ supportBox N, w i * ((η.word i : ℝ) - (vacuum i : ℝ))) =
      ∑ i ∈ siteBox (finiteMayaDiagram η).card,
        w i * ((η.word i : ℝ) - (vacuum i : ℝ)) := by
  let M := max N (finiteMayaDiagram η).card
  have hNM : N ≤ M := Nat.le_max_left _ _
  have hCM : (finiteMayaDiagram η).card ≤ M := Nat.le_max_right _ _
  have hN : supportBox N ⊆ siteBox M := by
    exact RandomizedRounding.lawBox_mono hNM
  have hC : siteBox (finiteMayaDiagram η).card ⊆ siteBox M := by
    exact RandomizedRounding.lawBox_mono hCM
  calc
    _ = ∑ i ∈ siteBox M, w i * ((η.word i : ℝ) - (vacuum i : ℝ)) := by
      apply Finset.sum_subset hN
      intro i hiM hiN
      rw [η.vacuum_outside i hiN]
      ring
    _ = ∑ i ∈ siteBox (finiteMayaDiagram η).card,
        w i * ((η.word i : ℝ) - (vacuum i : ℝ)) := by
      symm
      apply Finset.sum_subset hC
      intro i hiM hiC
      have hd : eta (finiteMayaDiagram η) i = vacuum i :=
        eta_eq_vacuum_of_notMem_siteBox_card hiC
      have ho : η.word i = vacuum i := by
        rw [← eta_finiteMayaDiagram]
        exact hd
      rw [ho]
      ring

/-- The constructed diagram has the cardinality prescribed by the exact
weighted Maya area. -/
theorem card_finiteMayaDiagram_of_weighted_area {N : ℕ}
    (η : FiniteMayaConfiguration N) {n : ℕ}
    (harea : (∑ i ∈ supportBox N,
      ((i : ℝ) + 1 / 2) * ((η.word i : ℝ) - (vacuum i : ℝ))) = (n : ℝ)) :
    (finiteMayaDiagram η).card = n := by
  have hinv := sum_configuration_eq_sum_diagram_cardBox η
    (fun i => (i : ℝ) + 1 / 2)
  have hsize := maya_size_etaBox (finiteMayaDiagram η)
  have hcast : ((finiteMayaDiagram η).card : ℝ) = (n : ℝ) := by
    calc
      _ = ∑ i ∈ siteBox (finiteMayaDiagram η).card,
          ((i : ℝ) + 1 / 2) *
            ((eta (finiteMayaDiagram η) i : ℝ) - (vacuum i : ℝ)) := hsize.symm
      _ = ∑ i ∈ siteBox (finiteMayaDiagram η).card,
          ((i : ℝ) + 1 / 2) * ((η.word i : ℝ) - (vacuum i : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [eta_finiteMayaDiagram]
      _ = ∑ i ∈ supportBox N,
          ((i : ℝ) + 1 / 2) * ((η.word i : ℝ) - (vacuum i : ℝ)) := hinv.symm
      _ = (n : ℝ) := harea
  exact_mod_cast hcast

end LargestTypicalDegrees
