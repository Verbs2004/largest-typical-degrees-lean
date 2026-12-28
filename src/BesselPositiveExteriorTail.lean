/-
Positive-arm Bessel exterior tails at the near/far cutoff.

The negative arm is identified with the positive arm by the negated-order
Bessel identity.  A positive diagonal is estimated by splitting its defining
Bessel-square tail at an arbitrary far cutoff `M ≥ 4t`.
-/
import ExponentialLogCubeBound

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.PlancherelMaya

/-- The one-sided Bessel diagonal tail with the first index shifted to zero. -/
noncomputable def positiveBesselDefectTail (N : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  besselProjectionX ((N + n : ℕ) : ℤ) ((N + n : ℕ) : ℤ) (2 * t)

lemma summable_positiveBesselDefectTail (N : ℕ) (t : ℝ) :
    Summable (positiveBesselDefectTail N t) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ =>
    besselProjectionX (n : ℤ) (n : ℤ) (2 * t)) N).2
    (summable_besselProjectionX_natDiag (2 * t))
  change Summable (fun n : ℕ =>
    besselProjectionX ((N + n : ℕ) : ℤ) ((N + n : ℕ) : ℤ) (2 * t))
  simpa only [Nat.add_comm] using h

/-- Reindex a cutoff natural-index sum as a shifted positive Bessel tail. -/
lemma tsum_if_positive_defect_eq_tail (N : ℕ) (t : ℝ) :
    (∑' n : ℕ, if N ≤ n then besselDefectProbability (2 * t) (n : ℤ) else 0) =
      ∑' n : ℕ, positiveBesselDefectTail N t n := by
  let G : ℕ → ℝ := fun n =>
    if N ≤ n then besselDefectProbability (2 * t) (n : ℤ) else 0
  have hinj : Function.Injective (fun k : ℕ => N + k) := by
    intro a b hab
    dsimp at hab
    omega
  have hsupp : Function.support G ⊆ Set.range (fun k : ℕ => N + k) := by
    intro n hn
    have hN : N ≤ n := by
      by_contra hnot
      exact hn (by simp [G, hnot])
    refine ⟨n - N, ?_⟩
    dsimp
    omega
  have h := hinj.tsum_eq (f := G) hsupp
  symm
  calc
    (∑' n : ℕ, positiveBesselDefectTail N t n) = ∑' k : ℕ, G (N + k) := by
      apply tsum_congr
      intro k
      have hk : ¬((N : ℤ) + (k : ℤ)) < 0 := not_lt.mpr (by positivity)
      simp [G, positiveBesselDefectTail, besselDefectProbability, hk]
    _ = ∑' n : ℕ, G n := h

/-- Positive and negative paper-exterior defects both reduce to the same
shifted positive Bessel tail. -/
theorem tsum_paperExteriorDefect_eq_two_mul (N : ℕ) (t : ℝ) :
    (∑' i : ℤ, paperExteriorDefect N (2 * t) i) =
      2 * ∑' n : ℕ, positiveBesselDefectTail N t n := by
  let f := paperExteriorDefect N (2 * t)
  let G : ℕ → ℝ := fun n =>
    if N ≤ n then besselDefectProbability (2 * t) (n : ℤ) else 0
  have hf : Summable f := summable_paperExteriorDefect N (2 * t)
  have hnat : Summable (fun n : ℕ => f (n : ℤ)) :=
    hf.comp_injective Nat.cast_injective
  have hneg : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := by
    apply hf.comp_injective
    intro a b hab
    have heq : Int.negSucc a = Int.negSucc b := by
      simpa only [Int.negSucc_eq] using hab
    exact Int.negSucc.inj heq
  rw [tsum_of_nat_of_neg_add_one hnat hneg]
  have hpos : (fun n : ℕ => f (n : ℤ)) = G := by
    funext n
    dsimp [G]
    by_cases h : N ≤ n
    · have hn0 : ¬(n : ℤ) < 0 := not_lt.mpr (by positivity)
      have hbox : (n : ℤ) ∉ paperSupportBox N := by
        simp only [paperSupportBox, Finset.mem_Ico, not_and_or, not_le]
        right
        exact not_lt.mpr (by exact_mod_cast h)
      simp [f, paperExteriorDefect, h, hbox, besselDefectProbability, hn0]
    · have hn : n < N := Nat.lt_of_not_ge h
      have hn' : (n : ℤ) < (N : ℤ) := by exact_mod_cast hn
      have hbox : (n : ℤ) ∈ paperSupportBox N := by
        simp only [paperSupportBox, Finset.mem_Ico]
        constructor
        · have : (0 : ℤ) ≤ (n : ℤ) := by positivity
          omega
        · exact hn'
      simp [f, paperExteriorDefect, h, hbox]
  have hnegative : (fun n : ℕ => f (-((n : ℤ) + 1))) = G := by
    funext n
    dsimp [G]
    by_cases h : N ≤ n
    · have hbox : -((n : ℤ) + 1) ∉ paperSupportBox N := by
        simp only [paperSupportBox, Finset.mem_Ico, not_and_or, not_le]
        left
        have hn : (N : ℤ) ≤ (n : ℤ) := by exact_mod_cast h
        omega
      have hnegzero : -((n : ℤ) + 1) < 0 := by
        have : (0 : ℤ) ≤ (n : ℤ) := by positivity
        omega
      have hsite : -((n : ℤ) + 1) = Int.negSucc n := by
        simp only [Int.negSucc_eq]
      simp only [f, paperExteriorDefect, hbox, if_pos, besselDefectProbability,
        hnegzero]
      rw [hsite, one_sub_besselProjectionX_negSucc]
      have hn0 : ¬(n : ℤ) < 0 := not_lt.mpr (by positivity)
      simp [h, hn0]
    · have hn : n < N := Nat.lt_of_not_ge h
      have hbox : -((n : ℤ) + 1) ∈ paperSupportBox N := by
        simp only [paperSupportBox, Finset.mem_Ico]
        constructor
        · have hn' : (n : ℤ) < (N : ℤ) := by exact_mod_cast hn
          omega
        · have : (0 : ℤ) ≤ (n : ℤ) := by positivity
          omega
      have hnot : ¬(-((n : ℤ) + 1) ∉ paperSupportBox N) := not_not_intro hbox
      dsimp [f]
      rw [paperExteriorDefect, if_neg hnot]
      simp [h]
  rw [hpos, hnegative, tsum_if_positive_defect_eq_tail]
  ring

/-- A squared Bessel value above the positive cutoff has the common
near-edge exponential majorant. -/
lemma besselJ_sq_le_exp_neg_edge {N k : ℕ} {t : ℝ} (ht : 0 < t)
    (hN : 2 * t < (N : ℝ)) (hk : N ≤ k) :
    ‖besselJ k (2 * t)‖ ^ 2 ≤
      Real.exp (-besselEdgeExponent t ((N : ℝ) - 2 * t) / 2) := by
  have hkR : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2 : 2 * t < (k : ℝ) := hN.trans_le hkR
  have hJ := norm_besselJ_two_mul_le_near_far k ht hk2
  have hsq : ‖besselJ k (2 * t)‖ ^ 2 ≤
      (Real.exp (-(1 / 4 : ℝ) * besselEdgeExponent t ((k : ℝ) - 2 * t))) ^ 2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hJ 2).trans_eq
    rfl
  apply hsq.trans
  have hmono := besselEdgeExponent_mono ht (by linarith : 0 ≤ (N : ℝ) - 2 * t)
    (by linarith : (N : ℝ) - 2 * t ≤ (k : ℝ) - 2 * t)
  calc
    (Real.exp (-(1 / 4 : ℝ) * besselEdgeExponent t ((k : ℝ) - 2 * t))) ^ 2 =
        Real.exp (-besselEdgeExponent t ((k : ℝ) - 2 * t) / 2) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-besselEdgeExponent t ((N : ℝ) - 2 * t) / 2) := by
      apply Real.exp_le_exp.mpr
      linarith

/-- **One Bessel diagonal above `N` and below a far cutoff `M`.** -/
theorem besselProjectionX_diag_le_near {N M i : ℕ} {t : ℝ}
    (ht : 0 < t) (hN : 2 * t < (N : ℝ)) (hM : 4 * t ≤ (M : ℝ))
    (hiN : N ≤ i) (hiM : i < M) :
    besselProjectionX (i : ℤ) (i : ℤ) (2 * t) ≤
      ((M : ℝ) + farTailGeom) *
        Real.exp (-besselEdgeExponent t ((N : ℝ) - 2 * t) / 2) := by
  let F : ℕ → ℝ := fun a => ‖besselJ (i + a + 1) (2 * t)‖ ^ 2
  let k : ℕ := M - (i + 1)
  let E : ℝ := Real.exp (-besselEdgeExponent t ((N : ℝ) - 2 * t) / 2)
  have hiMR : (i : ℝ) < (M : ℝ) := by exact_mod_cast hiM
  have hiNR : (N : ℝ) ≤ (i : ℝ) := by exact_mod_cast hiN
  have hF : Summable F := by
    have hs := (summable_besselJZ_sq (2 * t)).comp_injective
      (i := fun a : ℕ => (i : ℤ) + ((a + 1 : ℕ) : ℤ)) (by
        intro a b hab
        dsimp at hab
        omega)
    apply hs.congr
    intro a
    dsimp [F]
    simp only [Function.comp_def, ← Int.ofNat_eq_natCast, besselJZ_ofNat,
      Real.norm_eq_abs, sq_abs]
    congr 2
  have hK : besselProjectionX (i : ℤ) (i : ℤ) (2 * t) = ∑' a : ℕ, F a := by
    unfold besselProjectionX besselTail
    apply tsum_congr
    intro a
    dsimp [F]
    simp only [← Int.ofNat_eq_natCast, besselJZ_ofNat, Real.norm_eq_abs, sq_abs]
    rw [← pow_two]
    congr 2
  have hsplit := hF.sum_add_tsum_nat_add k
  have hnear : (∑ a ∈ Finset.range k, F a) ≤ (k : ℝ) * E := by
    calc
      (∑ a ∈ Finset.range k, F a) ≤ ∑ _a ∈ Finset.range k, E := by
        apply Finset.sum_le_sum
        intro a ha
        apply besselJ_sq_le_exp_neg_edge ht hN
        omega
      _ = (k : ℝ) * E := by simp [nsmul_eq_mul]
  have hfar_set : (fun a : ℕ => F (a + k)) =
      (fun a : ℕ => ‖besselJ (M + a) (2 * t)‖ ^ 2) := by
    funext a
    dsimp [F, k]
    have hki : i + 1 ≤ M := by omega
    have hindex : i + (a + (M - (i + 1))) + 1 = M + a := by omega
    rw [hindex]
  have hfar : (∑' a : ℕ, F (a + k)) ≤
      Real.exp (-((M : ℝ) - 2 * t) / 2) * farTailGeom := by
    rw [hfar_set]
    exact tsum_besselJ_sq_shift_far_le M ht hM
  have hEfar : Real.exp (-((M : ℝ) - 2 * t) / 2) ≤ E := by
    apply Real.exp_le_exp.mpr
    have hq : besselEdgeExponent t ((N : ℝ) - 2 * t) ≤ (N : ℝ) - 2 * t :=
      besselEdgeExponent_le_left _ _
    have hNM : (N : ℝ) ≤ (M : ℝ) := hiNR.trans hiMR.le
    change -((M : ℝ) - 2 * t) / 2 ≤
      -besselEdgeExponent t ((N : ℝ) - 2 * t) / 2
    linarith
  have hfarE : (∑' a : ℕ, F (a + k)) ≤ farTailGeom * E := by
    have hmul := mul_le_mul_of_nonneg_right hEfar farTailGeom_pos.le
    exact hfar.trans (by simpa [mul_comm] using hmul)
  have hkM : (k : ℝ) ≤ (M : ℝ) := by
    have hknat : k ≤ M := by dsimp [k]; omega
    exact_mod_cast hknat
  rw [hK, ← hsplit]
  have hsum : (∑ a ∈ Finset.range k, F a) + (∑' a : ℕ, F (a + k)) ≤
      ((M : ℝ) + farTailGeom) * E := by
    have hadd := add_le_add hnear hfarE
    have hmul := mul_le_mul_of_nonneg_right hkM (show 0 ≤ E by positivity)
    calc
      (∑ a ∈ Finset.range k, F a) + (∑' a : ℕ, F (a + k)) ≤
          (k : ℝ) * E + farTailGeom * E := hadd
      _ ≤ (M : ℝ) * E + farTailGeom * E := add_le_add_left hmul _
      _ = ((M : ℝ) + farTailGeom) * E := by ring
  exact hsum

end LargestTypicalDegrees.Concentration
