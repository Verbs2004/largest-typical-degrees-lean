/-
Summable-scale bound for the paper exterior defect series.

A positive Bessel tail is bounded by a quadratic cutoff factor times the
near-edge exponential.  Both arms together then inherit an explicit
inverse-tenth-power bound from the log-cube comparison theorem.
-/
import BesselPositiveExteriorTail

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.PlancherelMaya

lemma farTailGeom_one_le : 1 ≤ farTailGeom := by
  have he : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he0 : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
  have hbase0 : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) := by linarith
  have hbase1 : 1 - Real.exp (-(1 / 2 : ℝ)) ≤ 1 := by linarith
  exact (one_le_inv₀ hbase0).2 hbase1

/-- The cutoff coefficient used for a positive exterior tail. -/
noncomputable def exteriorTailCoefficient (M : ℕ) : ℝ :=
  (M : ℝ) * ((M : ℝ) + farTailGeom) + farTailGeom ^ 2

lemma exteriorTailCoefficient_nonneg (M : ℕ) :
    0 ≤ exteriorTailCoefficient M := by
  unfold exteriorTailCoefficient
  have hG := farTailGeom_pos
  positivity

/-- **Positive Bessel tail bound at any near cutoff `N > 2t` and far cutoff
`M ≥ 4t`.** -/
theorem tsum_positiveBesselDefectTail_le {N M : ℕ} {t : ℝ}
    (ht : 0 < t) (hN : 2 * t < (N : ℝ)) (hM : 4 * t ≤ (M : ℝ)) :
    (∑' n : ℕ, positiveBesselDefectTail N t n) ≤
      exteriorTailCoefficient M *
        Real.exp (-besselEdgeExponent t ((N : ℝ) - 2 * t) / 2) := by
  let E : ℝ := Real.exp (-besselEdgeExponent t ((N : ℝ) - 2 * t) / 2)
  have hE : 0 ≤ E := by positivity
  by_cases hNM : N ≤ M
  · have hbase : Real.exp (-((M : ℝ) - 2 * t) / 2) ≤ E := by
      apply Real.exp_le_exp.mpr
      have hq := besselEdgeExponent_le_left t ((N : ℝ) - 2 * t)
      have hMR : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
      change -((M : ℝ) - 2 * t) / 2 ≤
        -besselEdgeExponent t ((N : ℝ) - 2 * t) / 2
      linarith
    let k : ℕ := M - N
    have hsplit := (summable_positiveBesselDefectTail N t).sum_add_tsum_nat_add k
    have hnear : (∑ n ∈ Finset.range k, positiveBesselDefectTail N t n) ≤
        (M : ℝ) * ((M : ℝ) + farTailGeom) * E := by
      calc
        (∑ n ∈ Finset.range k, positiveBesselDefectTail N t n) ≤
            ∑ _n ∈ Finset.range k, ((M : ℝ) + farTailGeom) * E := by
          apply Finset.sum_le_sum
          intro n hn
          apply besselProjectionX_diag_le_near ht hN hM
          · exact Nat.le_add_right N n
          · have hnk : n < k := Finset.mem_range.mp hn
            dsimp [k] at hnk
            omega
        _ = (k : ℝ) * (((M : ℝ) + farTailGeom) * E) := by
          simp [nsmul_eq_mul]
        _ ≤ (M : ℝ) * (((M : ℝ) + farTailGeom) * E) := by
          apply mul_le_mul_of_nonneg_right _
            (mul_nonneg (add_nonneg (by positivity) farTailGeom_pos.le) hE)
          have hk : k ≤ M := by dsimp [k]; omega
          exact_mod_cast hk
        _ = (M : ℝ) * ((M : ℝ) + farTailGeom) * E := by ring
    have hfar_index : (fun n : ℕ => positiveBesselDefectTail N t (n + k)) =
        (fun n : ℕ => besselProjectionX ((M + n : ℕ) : ℤ) ((M + n : ℕ) : ℤ) (2 * t)) := by
      funext n
      unfold positiveBesselDefectTail
      have hki : N + (n + k) = M + n := by dsimp [k]; omega
      rw [hki]
    have hfar : (∑' n : ℕ, positiveBesselDefectTail N t (n + k)) ≤
        farTailGeom ^ 2 * E := by
      rw [hfar_index]
      have h := tsum_farPositiveDefect_le M ht hM
      have hmul := mul_le_mul_of_nonneg_left hbase
        (mul_nonneg farTailGeom_pos.le farTailGeom_pos.le)
      apply h.trans
      unfold farTailBase
      calc
        Real.exp (-((M : ℝ) - 2 * t) / 2) * farTailGeom * farTailGeom ≤
            E * farTailGeom * farTailGeom := by
          simpa only [mul_comm, mul_left_comm, mul_assoc] using hmul
        _ = farTailGeom ^ 2 * E := by ring
    rw [← hsplit]
    have hadd := add_le_add hnear hfar
    apply hadd.trans_eq
    unfold exteriorTailCoefficient
    ring
  · have hMN : M < N := Nat.lt_of_not_ge hNM
    have hN4 : 4 * t ≤ (N : ℝ) := by
      have hMR : (M : ℝ) < (N : ℝ) := by exact_mod_cast hMN
      linarith
    have hfar := tsum_farPositiveDefect_le N ht hN4
    have hbaseN : Real.exp (-((N : ℝ) - 2 * t) / 2) ≤ E := by
      apply Real.exp_le_exp.mpr
      have hq := besselEdgeExponent_le_left t ((N : ℝ) - 2 * t)
      linarith
    unfold farTailBase at hfar
    apply hfar.trans
    have hmul := mul_le_mul_of_nonneg_left hbaseN
      (mul_nonneg farTailGeom_pos.le farTailGeom_pos.le)
    have hnormalized : Real.exp (-((N : ℝ) - 2 * t) / 2) * farTailGeom * farTailGeom ≤
        E * farTailGeom * farTailGeom := by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hmul
    apply hnormalized.trans
    have hcoeff : farTailGeom ^ 2 ≤ exteriorTailCoefficient M := by
      unfold exteriorTailCoefficient
      have hG := farTailGeom_pos
      have hnon : 0 ≤ (M : ℝ) * ((M : ℝ) + farTailGeom) := by positivity
      linarith
    have hmul2 := mul_le_mul_of_nonneg_right hcoeff hE
    calc
      E * farTailGeom * farTailGeom = farTailGeom ^ 2 * E := by ring
      _ ≤ exteriorTailCoefficient M * E := hmul2

/-- Polynomial constant in the exterior estimate at the paper cutoff. -/
noncomputable def goodEventExteriorPolyConst : ℝ :=
  25 + 5 * farTailGeom + farTailGeom ^ 2

lemma goodEventExteriorPolyConst_nonneg : 0 ≤ goodEventExteriorPolyConst := by
  unfold goodEventExteriorPolyConst
  have hG := farTailGeom_pos
  positivity

lemma four_le_ceil_four_mul {t : ℝ} : 4 * t ≤ (⌈4 * t⌉₊ : ℝ) :=
  Nat.le_ceil _

lemma ceil_four_mul_le_five_mul {t : ℝ} (ht : 1 ≤ t) :
    (⌈4 * t⌉₊ : ℝ) ≤ 5 * t := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ 4 * t by positivity)
  linarith

lemma two_mul_lt_goodEventRadius {t : ℝ} (ht : 3 ≤ t) :
    2 * t < (goodEventRadius t : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hw : 1 ≤ goodEventWidth t := one_le_goodEventWidth ht
  have h := goodEventRadius_sub_two_mul_ge_width ht0
  linarith

/-- **Both exterior arms at the paper cutoff, with a quadratic factor and an
exponential log-cube factor.** -/
theorem tsum_paperExteriorDefect_goodEvent_le_log_cube {t : ℝ} (ht : 27 ≤ t) :
    (∑' i : ℤ, paperExteriorDefect (goodEventRadius t) (2 * t) i) ≤
      (2 * goodEventExteriorPolyConst) * t ^ 2 *
        Real.exp (-(1 / 6 : ℝ) * (Real.log t) ^ 3) := by
  let N := goodEventRadius t
  let M := ⌈4 * t⌉₊
  let E := Real.exp (-besselEdgeExponent t ((N : ℝ) - 2 * t) / 2)
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hN : 2 * t < (N : ℝ) := two_mul_lt_goodEventRadius (by linarith)
  have hM : 4 * t ≤ (M : ℝ) := four_le_ceil_four_mul
  have htail := tsum_positiveBesselDefectTail_le (N := N) (M := M) ht0 hN hM
  rw [tsum_paperExteriorDefect_eq_two_mul]
  have hMle : (M : ℝ) ≤ 5 * t := ceil_four_mul_le_five_mul ht1
  have hG0 : 0 ≤ farTailGeom := farTailGeom_pos.le
  have hG1 : 1 ≤ farTailGeom := farTailGeom_one_le
  have hcoeff : exteriorTailCoefficient M ≤ goodEventExteriorPolyConst * t ^ 2 := by
    have hMC : (M : ℝ) + farTailGeom ≤ (5 + farTailGeom) * t := by
      nlinarith
    have hprod := mul_le_mul hMle hMC (by positivity) (by positivity)
    have ht2 : (1 : ℝ) ≤ t ^ 2 := by nlinarith
    have hG2 : farTailGeom ^ 2 ≤ farTailGeom ^ 2 * t ^ 2 := by
      have h := mul_le_mul_of_nonneg_left ht2 (sq_nonneg farTailGeom)
      nlinarith
    unfold exteriorTailCoefficient goodEventExteriorPolyConst
    nlinarith
  have hcoeff0 := exteriorTailCoefficient_nonneg M
  have hmul := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ E by positivity)
  have htail' : (∑' n : ℕ, positiveBesselDefectTail N t n) ≤
      goodEventExteriorPolyConst * t ^ 2 * E := htail.trans hmul
  have hEcomp : E ≤ Real.exp (-(1 / 6 : ℝ) * (Real.log t) ^ 3) := by
    apply Real.exp_le_exp.mpr
    have hq := log_cube_div_three_le_besselEdgeExponent_at_cutoff ht
      (d := (N : ℝ) - 2 * t) le_rfl
    linarith
  have hAmul := mul_le_mul_of_nonneg_left hEcomp
    (mul_nonneg goodEventExteriorPolyConst_nonneg (sq_nonneg t))
  have htwo := mul_le_mul_of_nonneg_left (htail'.trans hAmul) (by norm_num : (0 : ℝ) ≤ 2)
  apply htwo.trans_eq
  ring

/-- **An explicit inverse-tenth-power exterior bound, with a fully determined
constant supplied by the elementary log-cube comparison.** -/
theorem exists_paperExteriorDefect_goodEvent_le_inv_ten :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 27 ≤ t →
      (∑' i : ℤ, paperExteriorDefect (goodEventRadius t) (2 * t) i) ≤ D / t ^ 10 := by
  obtain ⟨D, hD, hbound⟩ := exists_mul_pow_mul_exp_neg_log_cube_le_inv_ten
    (c := (1 / 6 : ℝ)) (A := 2 * goodEventExteriorPolyConst)
    (by norm_num) (mul_nonneg (by norm_num) goodEventExteriorPolyConst_nonneg) 2
  refine ⟨D, hD, fun t ht => ?_⟩
  exact (tsum_paperExteriorDefect_goodEvent_le_log_cube ht).trans (hbound t ht)

end LargestTypicalDegrees.Concentration
