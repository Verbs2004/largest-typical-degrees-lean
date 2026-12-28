/-
Exterior potential weight at the paper's good-event cutoff.
-/
import GoodEventEnergyExpansion
import BesselFourthRootAlgebra

noncomputable section

open scoped BigOperators Topology NNReal ENNReal Classical
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.RandomizedRounding
open LargestTypicalDegrees.PlancherelMaya

/-- The first two terms of the cosh power series give its standard quadratic
lower bound. -/
lemma one_add_sq_div_two_le_cosh (y : ℝ) : 1 + y ^ 2 / 2 ≤ Real.cosh y := by
  have hs := Real.hasSum_cosh y
  rw [Real.cosh_eq_tsum]
  calc
    1 + y ^ 2 / 2 = ∑ n ∈ Finset.range 2, y ^ (2 * n) / ((2 * n).factorial : ℝ) := by
      norm_num [Finset.sum_range_succ]
    _ ≤ ∑' n : ℕ, y ^ (2 * n) / ((2 * n).factorial : ℝ) := by
      apply hs.summable.sum_le_tsum
      intro n _hn
      exact div_nonneg (by rw [pow_mul]; positivity) (by positivity)

/-- The sharp inequality `arcosh(1+u) ≤ √(2u)`. -/
theorem arcosh_one_add_le_sqrt_two_mul {u : ℝ} (hu : 0 ≤ u) :
    Real.arcosh (1 + u) ≤ Real.sqrt (2 * u) := by
  let y := Real.sqrt (2 * u)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hy_sq : y ^ 2 = 2 * u := by
    dsimp [y]
    rw [Real.sq_sqrt]
    positivity
  have hmain : 1 + u ≤ Real.cosh y := by
    have H := one_add_sq_div_two_le_cosh y
    rw [hy_sq] at H
    nlinarith [H]
  have H := (Real.arcosh_le_arcosh (show 0 < 1 + u by linarith)
    (Real.cosh_pos y)).2 hmain
  rwa [Real.arcosh_cosh hy] at H

/-- The exterior width in the paper's truncation window. -/
noncomputable def goodEventWidth (t : ℝ) : ℝ :=
  t ^ (1 / 3 : ℝ) * (Real.log t) ^ 2

/-- The paper's cutoff `N_0 = ceil (2t + t^(1/3) log(t)^2)`. -/
noncomputable def goodEventRadius (t : ℝ) : ℕ :=
  ⌈2 * t + goodEventWidth t⌉₊

lemma goodEventWidth_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ goodEventWidth t := by
  unfold goodEventWidth
  positivity

lemma one_le_goodEventWidth {t : ℝ} (ht : 3 ≤ t) : 1 ≤ goodEventWidth t := by
  have ht0 : 0 < t := by linarith
  have ha : 1 ≤ t ^ (1 / 3 : ℝ) := by
    have H := Real.rpow_le_rpow (show 0 ≤ (1 : ℝ) by norm_num)
      (show 1 ≤ t by linarith) (show 0 ≤ (1 / 3 : ℝ) by norm_num)
    simpa using H
  have hlog : 1 ≤ Real.log t := by
    have H := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans ht)
    simpa using H
  have hlogs : 1 ≤ (Real.log t) ^ 2 := one_le_pow₀ hlog
  unfold goodEventWidth
  calc
    1 = 1 * 1 := by norm_num
    _ ≤ t ^ (1 / 3 : ℝ) * (Real.log t) ^ 2 :=
      mul_le_mul ha hlogs (by norm_num) (by positivity)

lemma sqrt_cuberoot_div {t : ℝ} (ht : 0 < t) :
    Real.sqrt (t ^ (1 / 3 : ℝ) / t) = 1 / t ^ (1 / 3 : ℝ) := by
  let a := t ^ (1 / 3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  have ha3 : a ^ 3 = t := cube_root_rpow_cube ht
  have hdiv : a / t = (1 / a) ^ 2 := by
    apply (div_eq_iff ht.ne').2
    field_simp [ha.ne']
    nlinarith [ha3]
  change Real.sqrt (a / t) = 1 / a
  rw [hdiv, Real.sqrt_sq (by positivity : 0 ≤ 1 / a)]

lemma sqrt_two_mul_width_div {t : ℝ} (ht : 3 ≤ t) :
    Real.sqrt (2 * goodEventWidth t / t) =
      Real.sqrt 2 * (Real.log t / t ^ (1 / 3 : ℝ)) := by
  have ht0 : 0 < t := by linarith
  have hlog : 0 ≤ Real.log t := by
    have H : 1 ≤ Real.log t := by
      have H := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans ht)
      simpa using H
    linarith
  have ha : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
  rw [show 2 * goodEventWidth t / t =
      2 * (t ^ (1 / 3 : ℝ) / t) * (Real.log t) ^ 2 by
    unfold goodEventWidth
    ring]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (t ^ (1 / 3 : ℝ) / t)),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hlog,
    sqrt_cuberoot_div ht0]
  ring

/-- Sites in the truncation box outside the arcsine support. -/
noncomputable def goodEventExteriorSites (t : ℝ) : Finset ℤ :=
  (supportBox (goodEventRadius t)).filter (fun i => 2 * t < |(i : ℝ)|)

/-- There are only `O(w)` exterior sites on the two arms together. -/
lemma card_goodEventExteriorSites_le {t : ℝ} (ht : 3 ≤ t) :
    ((goodEventExteriorSites t).card : ℝ) ≤ 6 * goodEventWidth t := by
  have ht0 : 0 < t := by linarith
  let N := goodEventRadius t
  let C := ⌈2 * t⌉₊
  let K := ⌈goodEventWidth t⌉₊
  have hN : N ≤ C + K := by
    exact Nat.ceil_add_le (2 * t) (goodEventWidth t)
  have hC_le {z : ℤ} (hz : 0 ≤ z) (hzext : 2 * t < (z : ℝ)) : (C : ℤ) ≤ z := by
    have hn : C ≤ z.toNat := by
      apply Nat.ceil_le.mpr
      have hzR : (z.toNat : ℝ) = (z : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hz
      rw [hzR]
      exact hzext.le
    have hn' : (C : ℤ) ≤ (z.toNat : ℤ) := by exact_mod_cast hn
    rwa [Int.toNat_of_nonneg hz] at hn'
  have hsub : goodEventExteriorSites t ⊆
      (Finset.Icc (C : ℤ) (N : ℤ)) ∪ (Finset.Icc (-(N : ℤ)) (-(C : ℤ))) := by
    intro i hi
    have hiB : i ∈ supportBox N := (Finset.mem_filter.mp hi).1
    have hiext : 2 * t < |(i : ℝ)| := (Finset.mem_filter.mp hi).2
    have hiB' := Finset.mem_Icc.mp hiB
    by_cases hi0 : 0 ≤ i
    · apply Finset.mem_union_left
      apply Finset.mem_Icc.mpr
      refine ⟨?_, hiB'.2⟩
      have hi0R : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi0
      rw [abs_of_nonneg hi0R] at hiext
      exact hC_le hi0 hiext
    · apply Finset.mem_union_right
      apply Finset.mem_Icc.mpr
      refine ⟨hiB'.1, ?_⟩
      have hi0' : i < 0 := by omega
      have hi0R : (i : ℝ) < 0 := by exact_mod_cast hi0'
      rw [abs_of_neg hi0R] at hiext
      have H := hC_le (z := -i) (by omega) (by
        simpa only [Int.cast_neg] using hiext)
      omega
  have hpos : (Finset.Icc (C : ℤ) (N : ℤ)).card ≤ K + 1 := by
    rw [Int.card_Icc]
    have hNz : (N : ℤ) ≤ (C : ℤ) + (K : ℤ) := by exact_mod_cast hN
    omega
  have hneg : (Finset.Icc (-(N : ℤ)) (-(C : ℤ))).card ≤ K + 1 := by
    rw [Int.card_Icc]
    have hNz : (N : ℤ) ≤ (C : ℤ) + (K : ℤ) := by exact_mod_cast hN
    omega
  have hcard : (goodEventExteriorSites t).card ≤ 2 * (K + 1) := by
    calc
      (goodEventExteriorSites t).card ≤
          ((Finset.Icc (C : ℤ) (N : ℤ)) ∪
            (Finset.Icc (-(N : ℤ)) (-(C : ℤ)))).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.Icc (C : ℤ) (N : ℤ)).card +
          (Finset.Icc (-(N : ℤ)) (-(C : ℤ))).card := Finset.card_union_le _ _
      _ ≤ (K + 1) + (K + 1) := Nat.add_le_add hpos hneg
      _ = 2 * (K + 1) := by omega
  have hcardR : ((goodEventExteriorSites t).card : ℝ) ≤
      (2 * (K + 1) : ℕ) := by exact_mod_cast hcard
  have hK : (K : ℝ) < goodEventWidth t + 1 :=
    Nat.ceil_lt_add_one (goodEventWidth_nonneg ht0)
  have hw : 1 ≤ goodEventWidth t := one_le_goodEventWidth ht
  norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hcardR ⊢
  nlinarith

/-- Each exterior potential term is bounded by the common square-root
majorant, with the cutoff rounded into a factor of two. -/
lemma arcsinePotentialCorrection_le_sqrt_two_width_of_mem
    {t : ℝ} (ht : 3 ≤ t) {i : ℤ} (hi : i ∈ goodEventExteriorSites t) :
    arcsinePotentialCorrection t (i : ℝ) ≤
      Real.sqrt (2 * goodEventWidth t / t) := by
  have ht0 : 0 < t := by linarith
  have hiext : 2 * t < |(i : ℝ)| := (Finset.mem_filter.mp hi).2
  have hiB := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
  have hiInt : |i| ≤ (goodEventRadius t : ℤ) := abs_le.mpr ⟨hiB.1, hiB.2⟩
  have hiAbs : |(i : ℝ)| ≤ (goodEventRadius t : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast hiInt
  have hNup : (goodEventRadius t : ℝ) < 2 * t + goodEventWidth t + 1 := by
    exact Nat.ceil_lt_add_one
      (add_nonneg (by positivity) (goodEventWidth_nonneg ht0))
  have hw : 1 ≤ goodEventWidth t := one_le_goodEventWidth ht
  let d : ℝ := |(i : ℝ)| - 2 * t
  have hd0 : 0 ≤ d := by dsimp [d]; linarith
  have hd : d ≤ 2 * goodEventWidth t := by
    dsimp [d]
    linarith
  have harg : 1 + d / (2 * t) = |(i : ℝ)| / (2 * t) := by
    dsimp [d]
    field_simp [ht0.ne']
    <;> ring
  rw [arcsinePotentialCorrection, if_neg (not_le_of_gt hiext), ← harg]
  calc
    Real.arcosh (1 + d / (2 * t)) ≤ Real.sqrt (2 * (d / (2 * t))) :=
      arcosh_one_add_le_sqrt_two_mul (by positivity)
    _ = Real.sqrt (d / t) := by congr 1 <;> ring
    _ ≤ Real.sqrt (2 * goodEventWidth t / t) := by
      apply Real.sqrt_le_sqrt
      exact (div_le_div_iff_of_pos_right ht0).2 hd

/-- **Exterior potential weight at the actual paper cutoff.**  The explicit
constant is not optimized; the important scale is `O(log(t)^3)`. -/
theorem arcsineExteriorPotentialSum_goodEventRadius_le
    {t : ℝ} (ht : 3 ≤ t) :
    arcsineExteriorPotentialSum t (goodEventRadius t) ≤
      6 * Real.sqrt 2 * (Real.log t) ^ 3 := by
  have ht0 : 0 < t := by linarith
  have hzero : (∑ i ∈ (supportBox (goodEventRadius t)).filter
      (fun i : ℤ => ¬2 * t < |(i : ℝ)|), arcsinePotentialCorrection t (i : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rw [arcsinePotentialCorrection, if_pos (le_of_not_gt hi')]
  have hcard := card_goodEventExteriorSites_le ht
  have hsqrt := sqrt_two_mul_width_div ht
  have ha : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
  unfold arcsineExteriorPotentialSum
  rw [← Finset.sum_filter_add_sum_filter_not (supportBox (goodEventRadius t))
    (fun i : ℤ => 2 * t < |(i : ℝ)|)
    (fun i : ℤ => arcsinePotentialCorrection t (i : ℝ)),
    hzero, add_zero]
  change (∑ i ∈ goodEventExteriorSites t, arcsinePotentialCorrection t (i : ℝ)) ≤ _
  calc
    (∑ i ∈ goodEventExteriorSites t, arcsinePotentialCorrection t (i : ℝ)) ≤
        ∑ _i ∈ goodEventExteriorSites t, Real.sqrt (2 * goodEventWidth t / t) := by
      apply Finset.sum_le_sum
      intro i hi
      exact arcsinePotentialCorrection_le_sqrt_two_width_of_mem ht hi
    _ = ((goodEventExteriorSites t).card : ℝ) *
        Real.sqrt (2 * goodEventWidth t / t) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (6 * goodEventWidth t) * Real.sqrt (2 * goodEventWidth t / t) :=
      mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg _)
    _ = 6 * Real.sqrt 2 * (Real.log t) ^ 3 := by
      rw [hsqrt]
      unfold goodEventWidth
      field_simp [ha.ne']

/-- Logarithmic deterministic error after evaluating the exterior potential
sum at `goodEventRadius`. -/
noncomputable def goodEventLogError (t : ℝ) (J : ℕ) (R : ℝ) : ℝ :=
  2 * R * (6 * Real.sqrt 2 * (Real.log t) ^ 3) +
    2 * R * uniformFirstVariationBound +
    Real.log 2 * (2 * R) + goodEventTailBound (goodEventRadius t) J R

/-- The reference profile's support is contained in the paper cutoff. -/
theorem arcsineRoundedLaw_radius_le_goodEventRadius {t : ℝ} (ht : 3 ≤ t) :
    (arcsineRoundedLaw t).radius ≤ goodEventRadius t := by
  have ht0 : 0 < t := by linarith
  have hw : 1 ≤ goodEventWidth t := one_le_goodEventWidth ht
  have H := Nat.ceil_le_ceil (show 2 * t + 1 ≤ 2 * t + goodEventWidth t by linarith)
  rw [Nat.ceil_add_one (by positivity : 0 ≤ 2 * t)] at H
  change ⌈|2 * t|⌉₊ + 1 ≤ goodEventRadius t
  rw [abs_of_pos (by positivity : 0 < 2 * t)]
  exact H

/-- The actual energy/clipped-functional comparison with every deterministic
term evaluated at the paper's cutoff. -/
theorem abs_paperMayaEnergy_sub_reference_clipped_le_log
    {t : ℝ} (ht : 3 ≤ t) (μ : YoungDiagram) {J : ℕ} {R : ℝ}
    (hrow : μ.rowLen 0 ≤ goodEventRadius t)
    (hcol : μ.colLen 0 ≤ goodEventRadius t)
    (hN : (arcsineRoundedLaw t).radius ≤ goodEventRadius t)
    (hNc : goodEventRadius t ≤ μ.card)
    (hJ : 1 ≤ J) (hgood : MayaWindowGood (t := t) μ (goodEventRadius t) R) :
    |paperMayaEnergy t μ -
      (profileEnergy (cellBox (goodEventRadius t)) t (smoothedArcsine t) +
        clippedWindowEnergy R hookCoeff (Finset.Icc 2 J)
          (startBox (goodEventRadius t)) (mayaPerturbation μ (smoothedArcsine t)) -
        Real.log 2 * binaryReferenceDiagonal (goodEventRadius t)
          (smoothedArcsine t))| ≤ goodEventLogError t J R := by
  have ht0 : 0 < t := by linarith
  have hbase := abs_paperMayaEnergy_sub_reference_clipped_le
    (show 1 ≤ t by linarith) μ hrow hcol hN hNc hJ hgood
  obtain ⟨hx, hsum⟩ := mayaPerturbation_supportBox_arcsine ht0 μ hrow hcol hN hNc
  have hall := allIntervalGood_of_windowGood hx hgood
  have hR : 0 ≤ R := allIntervalGood_nonneg hall
  have hG := arcsineExteriorPotentialSum_goodEventRadius_le ht
  have hfirst : 2 * R * arcsineExteriorPotentialSum t (goodEventRadius t) ≤
      2 * R * (6 * Real.sqrt 2 * (Real.log t) ^ 3) :=
    mul_le_mul_of_nonneg_left hG (by positivity)
  unfold goodEventLogError
  apply hbase.trans
  unfold goodEventExpansionError
  exact add_le_add (add_le_add (add_le_add hfirst le_rfl) le_rfl) le_rfl

end LargestTypicalDegrees.Concentration
