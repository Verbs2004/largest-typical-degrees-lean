import FirstVariationPairing
import ReferenceEnergyFinal
import FinalIntegration

set_option maxHeartbeats 800000

/-!
# Tableau information of the actual rounded Young diagram
-/

noncomputable section

open scoped BigOperators Topology
open Finset Filter

namespace LargestTypicalDegrees

open RandomizedRounding

/-- The centered linear term for the actual rounded diagram is at most two. -/
theorem abs_binaryReferenceLinear_arcsineRoundedYoungDiagram_le_two {n : ℕ}
    (hn1 : 1 ≤ n) (hn : 16 ≤ n) :
    |binaryReferenceLinear n (smoothedArcsine (arcsineScale n))
      (mayaPerturbation (arcsineRoundedYoungDiagram hn1)
        (smoothedArcsine (arcsineScale n)))| ≤ 2 := by
  have ht : 0 < arcsineScale n := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  have hbox : (arcsineRoundedLaw (arcsineScale n)).radius ≤
      (arcsineRoundedYoungDiagram hn1).card := by
    rw [card_arcsineRoundedYoungDiagram hn1]
    exact arcsineEnergyRadius_le_card hn
  have hcum : ∀ r ≤ 2 * (arcsineRoundedYoungDiagram hn1).card + 1,
      |∑ k ∈ Finset.range r,
        mayaPerturbation (arcsineRoundedYoungDiagram hn1)
          (smoothedArcsine (arcsineScale n))
          (-((arcsineRoundedYoungDiagram hn1).card : ℤ) + (k : ℤ))| ≤ 1 := by
    intro r hr
    have hfun : mayaPerturbation (arcsineRoundedYoungDiagram hn1)
        (smoothedArcsine (arcsineScale n)) = roundedPerturbation (arcsineRoundedSelection n) := by
      calc
        _ = arcsineRoundedPerturbation n :=
          funext (mayaPerturbation_arcsineRoundedYoungDiagram hn1)
        _ = roundedPerturbation (arcsineRoundedSelection n) :=
          funext (arcsineRoundedPerturbation_eq_roundedPerturbation hn1)
    rw [card_arcsineRoundedYoungDiagram hn1, hfun,
      ← sum_Ico_int_eq_sum_range]
    change |intervalSum (roundedPerturbation (arcsineRoundedSelection n))
      (-(n : ℤ)) r| ≤ 1
    rw [intervalSum_roundedPerturbation]
    exact abs_arcsineRoundedDiscrepancy_sub_le_one hn1 _ _
  have H := abs_binaryReferenceLinear_arcsine_le_two ht _ hbox 1 (by norm_num) hcum
  simpa only [card_arcsineRoundedYoungDiagram hn1, mul_one] using H

/-- The binary diagonal differs from its leading term by at most one. -/
theorem abs_binaryReferenceDiagonal_arcsine_sub_main_le_one {n : ℕ}
    (hn1 : 1 ≤ n) (hn : 16 ≤ n) :
    |binaryReferenceDiagonal n (smoothedArcsine (arcsineScale n)) -
      8 * arcsineScale n / Real.pi ^ 2| ≤ 1 := by
  have ht : 0 < arcsineScale n := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  have hbox : (arcsineRoundedLaw (arcsineScale n)).radius ≤
      (arcsineRoundedYoungDiagram hn1).card := by
    rw [card_arcsineRoundedYoungDiagram hn1]
    exact arcsineEnergyRadius_le_card hn
  have hdiag := binaryReferenceDiagonal_arcsine ht hbox
  rw [card_arcsineRoundedYoungDiagram hn1] at hdiag
  rw [hdiag]
  have H := abs_diffAbsMoment_arcsine_sub_le (arcsineScale n)
  rw [continuousDiffAbsMoment_eq ht.le] at H
  change |(1 / 2 : ℝ) * diffAbsMoment (arcsineRoundedLaw (arcsineScale n)) -
    8 * arcsineScale n / Real.pi ^ 2| ≤ 1
  calc
    _ = |(1 / 2 : ℝ) * (diffAbsMoment (arcsineRoundedLaw (arcsineScale n)) -
        16 * arcsineScale n / Real.pi ^ 2)| := by congr 1; ring
    _ = (1 / 2 : ℝ) * |diffAbsMoment (arcsineRoundedLaw (arcsineScale n)) -
        16 * arcsineScale n / Real.pi ^ 2| := by rw [abs_mul]; norm_num
    _ ≤ (1 / 2 : ℝ) * 2 := mul_le_mul_of_nonneg_left H (by norm_num)
    _ = 1 := by norm_num

/-- The weighted Sturmian series is exactly the tail used in the maximal
reference energy. -/
theorem sturmianWeightedProfileEnergy_eq_maximal_tail :
    sturmianWeightedProfileEnergy =
      ∑' n : ℕ, hookCoeff (n + 2) * sturmianProfileA (n + 2) := by
  have H := summable_hookCoeff_mul_sturmianProfileA.sum_add_tsum_nat_add 2
  symm
  simpa [sturmianWeightedProfileEnergy, Finset.sum_range_succ, hookCoeff] using H

/-- The leading reference expression is exactly twice the maximal-degree
constant times the scale. -/
theorem maximalDegreeConstant_mul_two (t : ℝ) :
    2 * maximalDegreeConstant * t =
      (8 / Real.pi ^ 2 * Real.log Real.pi + sturmianWeightedProfileEnergy) * t := by
  unfold maximalDegreeConstant maximalDegreeReferenceEnergy
  rw [← sturmianWeightedProfileEnergy_eq_maximal_tail]
  ring

end LargestTypicalDegrees

namespace LargestTypicalDegrees

open RandomizedRounding

/-- **Explicit tableau-information asymptotic for the actual threshold-rounded
Young diagram.**  The logarithmic and first-variation errors are collected in
one finite estimate. -/
theorem abs_tableauInformation_arcsineRoundedYoungDiagram_sub_main_le
    {n : ℕ} (hn1 : 1 ≤ n) (hn : 16 ≤ n) :
    |tableauInformation (arcsineRoundedYoungDiagram hn1) -
      2 * maximalDegreeConstant * arcsineScale n| ≤
        56 * Real.sqrt (arcsineScale n) + 2 * uniformFirstVariationBound +
          10 * Real.log (2 * arcsineScale n) + 217 := by
  let μ := arcsineRoundedYoungDiagram hn1
  let t := arcsineScale n
  let rho := smoothedArcsine t
  let x := mayaPerturbation μ rho
  let V := ∑ i ∈ cellBox n, truncPotential t (2 * n) rho i * x i
  let Q := totalIntervalEnergy n x
  let diag := binaryReferenceDiagonal n rho
  let lin := binaryReferenceLinear n rho x
  let S := sturmianWeightedProfileEnergy
  have hcard : μ.card = n := card_arcsineRoundedYoungDiagram hn1
  have ht : 1 ≤ t := by
    have H := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1)
    simpa [t, arcsineScale] using H
  have ht0 : 0 < t := by linarith
  have hR : arcsineEnergyRadius n ≤ n := arcsineEnergyRadius_le_card hn
  have hbox : (arcsineRoundedLaw t).radius ≤ μ.card := by
    rw [hcard]
    exact hR
  have hb := tableauInformation_eq_arcsineReference_add_intervalEnergy ht0 μ hbox
  rw [hcard] at hb
  have hfun : x = roundedPerturbation (arcsineRoundedSelection n) := by
    calc
      x = arcsineRoundedPerturbation n := by
        exact funext (mayaPerturbation_arcsineRoundedYoungDiagram hn1)
      _ = roundedPerturbation (arcsineRoundedSelection n) :=
        funext (arcsineRoundedPerturbation_eq_roundedPerturbation hn1)
  have hV : |V| ≤ uniformFirstVariationBound := by
    dsimp [V]
    rw [hfun]
    exact abs_sum_truncPotential_mul_roundedPerturbation_le_uniform hn
  have hxR : ∀ i ∉ supportBox (arcsineEnergyRadius n), x i = 0 := by
    intro i hi
    rw [hfun, ← arcsineRoundedPerturbation_eq_roundedPerturbation hn1]
    exact arcsineRoundedPerturbation_eq_zero_of_notMem hn1 hi
  have hE : totalIntervalEnergy (arcsineEnergyRadius n) x = Q := by
    exact totalIntervalEnergy_eq_of_le hR hxR
  have hQ0 := abs_arcsineRoundedYoungDiagram_totalIntervalEnergy_sub_fullProfile_le_quarter hn1
  have hQ : |Q - t * S| ≤ 56 * Real.sqrt t := by
    calc
      |Q - t * S| = |totalIntervalEnergy (arcsineEnergyRadius n) x - t * S| := by rw [hE]
      _ ≤ 56 * Real.sqrt t := by
        simpa [x, μ, rho, t, S] using hQ0
  have hrho : ∀ i, i ∉ cellBox (arcsineEnergyRadius n) → rho i = vacuumProfile i := by
    intro i hi
    exact smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox ht0
      (N := arcsineEnergyRadius n) le_rfl hi
  have hp := profileEnergy_cellBox_eq_of_le hR t rho hrho
  have hRef : |profileEnergy (cellBox n) t rho -
      8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)| ≤
        209 + 9 * Real.log (2 * t) := by
    have H := abs_arcsine_referenceEnergy_sub_main_le ht
    change |profileEnergy (cellBox (arcsineEnergyRadius n)) t rho -
      8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)| ≤ _ at H
    rw [← hp] at H
    exact H
  have hDiag : |diag - 8 * t / Real.pi ^ 2| ≤ 1 := by
    exact abs_binaryReferenceDiagonal_arcsine_sub_main_le_one hn1 hn
  have hLin : |lin| ≤ 2 := by
    exact abs_binaryReferenceLinear_arcsineRoundedYoungDiagram_le_two hn1 hn
  have hDef : |factorialLinearDefect n| ≤
      Real.log (n : ℝ) / 2 + Real.log (2 * Real.pi) / 2 + 1 / (12 * (n : ℝ)) := by
    have H := abs_tableauInformation_sub_rescaledMayaEnergy_le (μ := μ)
      (by rw [hcard]; exact Nat.cast_pos.2 (by omega))
    rw [tableauInformation_eq_rescaledMayaEnergy_add_defect, hcard] at H
    simpa using H
  have hlogn : Real.log (n : ℝ) = 2 * Real.log t := by
    dsimp [t, arcsineScale]
    rw [Real.log_sqrt (Nat.cast_nonneg n)]
    ring
  rw [hlogn] at hDef
  have hlog2pi0 : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have hlog2pi : Real.log (2 * Real.pi) ≤ 8 :=
    (le_abs_self _).trans abs_log_two_pi_le_eight
  have hlog20 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hlog2 : Real.log 2 ≤ 1 := by
    have H := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    linarith
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hinv : 1 / (12 * (n : ℝ)) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    nlinarith
  have hlogt : Real.log t ≤ Real.log (2 * t) := by
    exact Real.log_le_log ht0 (by linarith)
  have hlinTerm : Real.log 2 * |lin| ≤ 2 := by
    calc
      _ ≤ Real.log 2 * 2 := mul_le_mul_of_nonneg_left hLin hlog20
      _ ≤ 2 := by nlinarith
  have hdiagTerm : Real.log 2 * |diag - 8 * t / Real.pi ^ 2| ≤ 1 := by
    calc
      _ ≤ Real.log 2 * 1 := mul_le_mul_of_nonneg_left hDiag hlog20
      _ ≤ 1 := by nlinarith
  have hb' : tableauInformation μ = profileEnergy (cellBox n) t rho +
      factorialLinearDefect n - 2 * V + Q - Real.log 2 * diag - Real.log 2 * lin := by
    simpa [V, Q, diag, lin, x, t, rho, arcsineScale, Nat.mul_comm] using hb
  have hmain : tableauInformation μ - 2 * maximalDegreeConstant * t =
      (profileEnergy (cellBox n) t rho - 8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)) +
      factorialLinearDefect n - 2 * V + (Q - t * S) - Real.log 2 * lin -
      Real.log 2 * (diag - 8 * t / Real.pi ^ 2) := by
    rw [hb']
    have hconst := maximalDegreeConstant_mul_two t
    have hlog : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi := by
      rw [Real.log_mul (by norm_num) Real.pi_ne_zero]
    rw [hlog, hconst]
    dsimp [V, Q, diag, lin, S]
    ring
  rw [hmain]
  have htri :
      |(profileEnergy (cellBox n) t rho - 8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)) +
        factorialLinearDefect n - 2 * V + (Q - t * S) - Real.log 2 * lin -
        Real.log 2 * (diag - 8 * t / Real.pi ^ 2)| ≤
      |profileEnergy (cellBox n) t rho - 8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)| +
        |factorialLinearDefect n| + 2 * |V| + |Q - t * S| + Real.log 2 * |lin| +
          Real.log 2 * |diag - 8 * t / Real.pi ^ 2| := by
    have h1 := abs_add_le
      (profileEnergy (cellBox n) t rho - 8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi) +
        factorialLinearDefect n - 2 * V + (Q - t * S) - Real.log 2 * lin)
      (-(Real.log 2 * (diag - 8 * t / Real.pi ^ 2)))
    have h2 := abs_add_le
      (profileEnergy (cellBox n) t rho - 8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi) +
        factorialLinearDefect n - 2 * V + (Q - t * S)) (-(Real.log 2 * lin))
    have h3 := abs_add_le
      (profileEnergy (cellBox n) t rho - 8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi) +
        factorialLinearDefect n - 2 * V) (Q - t * S)
    have h4 := abs_add_three
      (profileEnergy (cellBox n) t rho - 8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi))
      (factorialLinearDefect n) (-(2 * V))
    have hvabs : |-(2 * V)| = 2 * |V| := by
      rw [abs_neg, abs_mul]
      norm_num
    have hlabs : |-(Real.log 2 * lin)| = Real.log 2 * |lin| := by
      rw [abs_neg, abs_mul, abs_of_nonneg hlog20]
    have hdabs : |-(Real.log 2 * (diag - 8 * t / Real.pi ^ 2))| =
        Real.log 2 * |diag - 8 * t / Real.pi ^ 2| := by
      rw [abs_neg, abs_mul, abs_of_nonneg hlog20]
    rw [hdabs] at h1
    rw [hlabs] at h2
    rw [hvabs] at h4
    calc
      _ ≤ |(profileEnergy (cellBox n) t rho - 8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)) +
          factorialLinearDefect n - 2 * V + (Q - t * S) - Real.log 2 * lin| +
            Real.log 2 * |diag - 8 * t / Real.pi ^ 2| := by
        simpa only [sub_eq_add_neg] using h1
      _ ≤ (|(profileEnergy (cellBox n) t rho - 8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)) +
          factorialLinearDefect n - 2 * V + (Q - t * S)| + Real.log 2 * |lin|) +
            Real.log 2 * |diag - 8 * t / Real.pi ^ 2| := by
        simpa only [sub_eq_add_neg] using add_le_add_left h2 _
      _ ≤ ((|(profileEnergy (cellBox n) t rho - 8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi)) +
          factorialLinearDefect n - 2 * V| + |Q - t * S|) + Real.log 2 * |lin|) +
            Real.log 2 * |diag - 8 * t / Real.pi ^ 2| :=
        by simpa only [sub_eq_add_neg, neg_mul] using add_le_add_left (add_le_add_left h3 _) _
      _ ≤ (((|(profileEnergy (cellBox n) t rho - 8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi))| +
          |factorialLinearDefect n| + 2 * |V|) + |Q - t * S|) + Real.log 2 * |lin|) +
            Real.log 2 * |diag - 8 * t / Real.pi ^ 2| :=
        by simpa only [sub_eq_add_neg, neg_mul] using add_le_add_left (add_le_add_left (add_le_add_left h4 _) _) _
      _ = |(profileEnergy (cellBox n) t rho - 8 * t / Real.pi ^ 2 * Real.log (2 * Real.pi))| +
          |factorialLinearDefect n| + 2 * |V| + |Q - t * S| + Real.log 2 * |lin| +
            Real.log 2 * |diag - 8 * t / Real.pi ^ 2| := by ring
  exact htri.trans (by nlinarith)

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- The ordinary partition underlying the actual threshold-rounded diagram. -/
noncomputable def arcsineRoundedPartition {n : ℕ} (hn : 1 ≤ n) : Nat.Partition n :=
  youngDiagramToPartition (arcsineRoundedYoungDiagramOf hn)

/-- Its standard-tableau degree is the degree of the constructed diagram. -/
@[simp] theorem standardTableauDegree_arcsineRoundedPartition {n : ℕ} (hn : 1 ≤ n) :
    standardTableauDegree (arcsineRoundedPartition hn) =
      StandardYoungTableau.count (arcsineRoundedYoungDiagram hn) := by
  let μ : YoungDiagramOf n := arcsineRoundedYoungDiagramOf hn
  change StandardYoungTableau.count
    ((partitionYoungDiagramEquiv n) ((partitionYoungDiagramEquiv n).symm μ)).1 = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- **Explicit maximal-degree lower bound** from the actual threshold-rounded
partition. -/
theorem half_log_factorial_sub_maximalDegreeConstant_mul_scale_sub_error_le_log_max
    {n : ℕ} (hn1 : 1 ≤ n) (hn : 16 ≤ n) :
    (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) -
      maximalDegreeConstant * arcsineScale n -
      (56 * Real.sqrt (arcsineScale n) + 2 * uniformFirstVariationBound +
        10 * Real.log (2 * arcsineScale n) + 217) / 2 ≤
      Real.log (maxStandardTableauDegree n : ℝ) := by
  let μ := arcsineRoundedYoungDiagram hn1
  let P := arcsineRoundedPartition hn1
  let f := StandardYoungTableau.count μ
  let E := 56 * Real.sqrt (arcsineScale n) + 2 * uniformFirstVariationBound +
    10 * Real.log (2 * arcsineScale n) + 217
  have hcard : μ.card = n := card_arcsineRoundedYoungDiagram hn1
  have hI := abs_tableauInformation_arcsineRoundedYoungDiagram_sub_main_le hn1 hn
  have hupper : tableauInformation μ - 2 * maximalDegreeConstant * arcsineScale n ≤ E :=
    (abs_le.1 hI).2
  rw [tableauInformation, hcard] at hupper
  have hfdeg : f = standardTableauDegree P := by
    simp [f, P, μ]
  have hfM : f ≤ maxStandardTableauDegree n := by
    rw [hfdeg]
    exact standardTableauDegree_le_max P
  have hf0 : 0 < f := standardTableauCount_pos μ
  have hlogfM : Real.log (f : ℝ) ≤ Real.log (maxStandardTableauDegree n : ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast hf0
    · exact_mod_cast hfM
  change Real.log (n.factorial : ℝ) - 2 * Real.log (f : ℝ) -
    2 * maximalDegreeConstant * arcsineScale n ≤ E at hupper
  dsimp [E] at hupper
  linarith

end LargestTypicalDegrees

namespace LargestTypicalDegrees

/-- The uniform first-variation constant is nonnegative (take the empty sum). -/
theorem uniformFirstVariationBound_nonneg : 0 ≤ uniformFirstVariationBound := by
  have H := sum_abs_angleAverage_fullRoundingError_le_uniform
    (t := 1) (by norm_num) (∅ : Finset ℤ)
  simpa using H

/-- Quarter-root-only form of the rounded tableau-information estimate. -/
theorem abs_tableauInformation_arcsineRoundedYoungDiagram_sub_main_le_quarter
    {n : ℕ} (hn1 : 1 ≤ n) (hn : 16 ≤ n) :
    |tableauInformation (arcsineRoundedYoungDiagram hn1) -
      2 * maximalDegreeConstant * arcsineScale n| ≤
        (293 + 2 * uniformFirstVariationBound) * Real.sqrt (arcsineScale n) := by
  have H := abs_tableauInformation_arcsineRoundedYoungDiagram_sub_main_le hn1 hn
  have ht : 1 ≤ arcsineScale n := by
    have Ht := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1)
    simpa [arcsineScale] using Ht
  have ht0 : 0 < arcsineScale n := by linarith
  have hlogt : Real.log (arcsineScale n) ≤ 2 * (Real.sqrt (arcsineScale n) - 1) := by
    have Hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht0)
    have Hs := Real.log_sqrt (show 0 ≤ arcsineScale n from ht0.le)
    nlinarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have Hl := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    linarith
  have hlog : Real.log (2 * arcsineScale n) ≤ 2 * Real.sqrt (arcsineScale n) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt ht0)]
    linarith
  have hC := uniformFirstVariationBound_nonneg
  have hs : 1 ≤ Real.sqrt (arcsineScale n) := by
    have Hs := Real.sqrt_le_sqrt ht
    simpa using Hs
  exact H.trans (by nlinarith)

/-- Quarter-root-only form of the maximal-degree lower bound. -/
theorem half_log_factorial_sub_maximalDegreeConstant_mul_scale_sub_quarter_le_log_max
    {n : ℕ} (hn1 : 1 ≤ n) (hn : 16 ≤ n) :
    (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) -
      maximalDegreeConstant * arcsineScale n -
      (293 + 2 * uniformFirstVariationBound) * Real.sqrt (arcsineScale n) / 2 ≤
      Real.log (maxStandardTableauDegree n : ℝ) := by
  have H := half_log_factorial_sub_maximalDegreeConstant_mul_scale_sub_error_le_log_max hn1 hn
  have hlog : Real.log (2 * arcsineScale n) ≤ 2 * Real.sqrt (arcsineScale n) := by
    have ht : 1 ≤ arcsineScale n := by
      have Ht := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1)
      simpa [arcsineScale] using Ht
    have ht0 : 0 < arcsineScale n := by linarith
    have hlogt : Real.log (arcsineScale n) ≤ 2 * (Real.sqrt (arcsineScale n) - 1) := by
      have Hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht0)
      have Hs := Real.log_sqrt (show 0 ≤ arcsineScale n from ht0.le)
      nlinarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have Hl := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
      linarith
    rw [Real.log_mul (by norm_num) (ne_of_gt ht0)]
    linarith
  have hC := uniformFirstVariationBound_nonneg
  have hs : 1 ≤ Real.sqrt (arcsineScale n) := by
    have ht : 1 ≤ arcsineScale n := by
      have Ht := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1)
      simpa [arcsineScale] using Ht
    have Hs := Real.sqrt_le_sqrt ht
    simpa using Hs
  have hbound : 56 * Real.sqrt (arcsineScale n) + 2 * uniformFirstVariationBound +
      10 * Real.log (2 * arcsineScale n) + 217 ≤
        (293 + 2 * uniformFirstVariationBound) * Real.sqrt (arcsineScale n) := by
    nlinarith
  linarith

end LargestTypicalDegrees
