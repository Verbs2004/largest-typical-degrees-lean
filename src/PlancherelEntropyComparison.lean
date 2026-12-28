/-
Rank-matched comparison of the paper's Maya energy and Plancherel information.

At rank `n`, the energy scale is `t = sqrt n`.  The paper's factor-two energy
window and the Stirling defect fit strictly inside the factor-three entropy
window.  All estimates here are deterministic and pointwise for positive `n`.
-/
import PlancherelRankLaw

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory Real ProbabilityTheory

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees LargestTypicalDegrees.Poissonized

local instance instEntropyComparisonAllYoungDiagramsMeasurableSpace :
    MeasurableSpace AllYoungDiagrams := ⊤
local instance instEntropyComparisonAllYoungDiagramsDiscreteMeasurableSpace :
    DiscreteMeasurableSpace AllYoungDiagrams := ⟨fun _s => trivial⟩
local instance instEntropyComparisonPartitionMeasurableSpace (n : ℕ) :
    MeasurableSpace (Nat.Partition n) := ⊤
local instance instEntropyComparisonPartitionDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (Nat.Partition n) := ⟨fun _s => trivial⟩

/-- The exact information functional on a ranked diagram. -/
noncomputable def rankedTableauInformation (Λ : AllYoungDiagrams) : ℝ :=
  tableauInformation Λ.2.1

/-- The paper's `2 * sqrt t * log(t+2)^3` energy window at `t = sqrt n`. -/
noncomputable def poissonEnergyWindow (n : ℕ) : ℝ :=
  2 * Real.sqrt (Real.sqrt (n : ℝ)) * Real.log (Real.sqrt (n : ℝ) + 2) ^ 3

/-- The diagonal-rank entropy exceptional event on the common ranked-diagram
space.  The rank restriction is essential when this event is used under the
Poisson mixture; it is automatic under the rank-conditional law. -/
noncomputable def rankedEntropyBad (H : ℝ) (n : ℕ) : Set AllYoungDiagrams :=
  {Λ | Λ.1 = n ∧
    plancherelEntropyWindow n < |rankedTableauInformation Λ - H * Real.sqrt (n : ℝ)|}

/-- The energy exceptional event at the diagonal Poisson scale `t = sqrt n`. -/
noncomputable def rankedEnergyBad (H : ℝ) (n : ℕ) : Set AllYoungDiagrams :=
  {Λ | poissonEnergyWindow n <
    |rankedPaperMayaEnergy (Real.sqrt (n : ℝ)) Λ - H * Real.sqrt (n : ℝ)|}

lemma measurableSet_rankedEntropyBad (H : ℝ) (n : ℕ) :
    MeasurableSet (rankedEntropyBad H n) := by
  trivial

lemma measurableSet_rankedEnergyBad (H : ℝ) (n : ℕ) :
    MeasurableSet (rankedEnergyBad H n) := by
  trivial

@[simp] lemma rankedTableauInformation_partitionToAll (n : ℕ) (P : Nat.Partition n) :
    rankedTableauInformation (partitionToAll n P) =
      tableauInformation (partitionYoungDiagramEquiv n P).1 := rfl

/-- Rank matching identifies the Poisson-scale energy with the finite rescaled
Maya energy used in the exact hook-length formula. -/
theorem rankedPaperMayaEnergy_partitionToAll (n : ℕ) (P : Nat.Partition n) :
    rankedPaperMayaEnergy (Real.sqrt (n : ℝ)) (partitionToAll n P) =
      rescaledMayaEnergy (partitionYoungDiagramEquiv n P).1 := by
  change paperMayaEnergy (Real.sqrt (n : ℝ)) (partitionYoungDiagramEquiv n P).1 = _
  simpa only [(partitionYoungDiagramEquiv n P).2] using
    paperMayaEnergy_sqrt_eq_rescaledMayaEnergy (partitionYoungDiagramEquiv n P).1

lemma sqrt_sqrt_natCast (n : ℕ) :
    Real.sqrt (Real.sqrt (n : ℝ)) = (n : ℝ) ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1
  ring

lemma log_two_pi_div_two_le_one : Real.log (2 * Real.pi) / 2 ≤ 1 := by
  have hexp : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : (7 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hpi : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
  rw [div_le_one (by norm_num),
    Real.log_le_iff_le_exp (by positivity : (0 : ℝ) < 2 * Real.pi)]
  linarith

private lemma cubic_log_margin {L : ℝ} (hL : 4 / 3 ≤ L) :
    L / 2 + 1 + 1 / 12 ≤ L ^ 3 := by
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hcube : (4 / 3 : ℝ) * L ^ 2 ≤ L ^ 3 := by
    calc
      (4 / 3 : ℝ) * L ^ 2 ≤ L * L ^ 2 :=
        mul_le_mul_of_nonneg_right hL (sq_nonneg L)
      _ = L ^ 3 := by ring
  nlinarith [sq_nonneg (L - 4 / 3)]

/-- The Stirling comparison error is at most one third of the paper's entropy
window.  This deliberately uses loose numerical bounds; no asymptotics remain. -/
theorem stirlingDefect_le_entropyMargin {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) / 2 + Real.log (2 * Real.pi) / 2 + 1 / (12 * (n : ℝ)) ≤
      (n : ℝ) ^ (1 / 4 : ℝ) * Real.log ((n : ℝ) + 2) ^ 3 := by
  by_cases hn1 : n = 1
  · subst n
    have hlogpi := log_two_pi_div_two_le_one
    have hlog3 : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
    norm_num
    nlinarith [sq_nonneg (Real.log 3), sq_nonneg (Real.log 3 - 1)]
  · have hn2 : 2 ≤ n := by omega
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by
      have h := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) zero_le_one
      norm_num at h ⊢
      exact h
    have hlog4 : (4 / 3 : ℝ) ≤ Real.log 4 := by
      have heq : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [heq]
      linarith
    have hL : (4 / 3 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
      apply hlog4.trans
      apply Real.log_le_log (by norm_num)
      exact_mod_cast (show 4 ≤ n + 2 by omega)
    have hL0 : (0 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by linarith
    have hlogn : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
      apply Real.log_le_log hnpos
      linarith
    have hrecip : 1 / (12 * (n : ℝ)) ≤ 1 / 12 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 12)).2
      nlinarith
    have hrpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num) hnR
        (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      simpa using h
    calc
      Real.log (n : ℝ) / 2 + Real.log (2 * Real.pi) / 2 + 1 / (12 * (n : ℝ)) ≤
          Real.log ((n : ℝ) + 2) / 2 + 1 + 1 / 12 := by
        linarith [log_two_pi_div_two_le_one]
      _ ≤ Real.log ((n : ℝ) + 2) ^ 3 := cubic_log_margin hL
      _ = 1 * Real.log ((n : ℝ) + 2) ^ 3 := by ring
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * Real.log ((n : ℝ) + 2) ^ 3 :=
        mul_le_mul_of_nonneg_right hrpow (pow_nonneg hL0 3)

/-- The factor-two Poisson energy window is at most two thirds of the entropy
window for every positive rank. -/
theorem poissonEnergyWindow_le_two_thirds {n : ℕ} (hn : 1 ≤ n) :
    poissonEnergyWindow n ≤
      2 * (n : ℝ) ^ (1 / 4 : ℝ) * Real.log ((n : ℝ) + 2) ^ 3 := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    apply (Real.sqrt_le_left hn0).2
    nlinarith
  have hlog : Real.log (Real.sqrt (n : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) := by
    apply Real.log_le_log (by positivity)
    linarith
  have hlog0 : 0 ≤ Real.log (Real.sqrt (n : ℝ) + 2) := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hnR
    linarith
  have hcube : Real.log (Real.sqrt (n : ℝ) + 2) ^ 3 ≤
      Real.log ((n : ℝ) + 2) ^ 3 := pow_le_pow_left₀ hlog0 hlog 3
  rw [poissonEnergyWindow, sqrt_sqrt_natCast]
  have hq0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hn0 _
  nlinarith [mul_le_mul_of_nonneg_left hcube
    (show 0 ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) by positivity)]

/-- On a fixed positive rank, the entropy exceptional event is contained in
the paper's actual energy exceptional event. -/
theorem partitionToAll_entropyBad_subset_energyBad {n : ℕ} (hn : 1 ≤ n)
    (H : ℝ) (P : Nat.Partition n)
    (hP : partitionToAll n P ∈ rankedEntropyBad H n) :
    partitionToAll n P ∈ rankedEnergyBad H n := by
  have hP := hP.2
  have hnpos : 0 < (partitionYoungDiagramEquiv n P).1.card := by
    rw [(partitionYoungDiagramEquiv n P).2]
    exact hn
  have hdefect := abs_tableauInformation_sub_rescaledMayaEnergy_le hnpos
  rw [← rankedPaperMayaEnergy_partitionToAll n P,
    ← rankedTableauInformation_partitionToAll n P,
    (partitionYoungDiagramEquiv n P).2] at hdefect
  have hmargin := stirlingDefect_le_entropyMargin hn
  have hdefect' : |rankedTableauInformation (partitionToAll n P) -
      rankedPaperMayaEnergy (Real.sqrt (n : ℝ)) (partitionToAll n P)| ≤
      (n : ℝ) ^ (1 / 4 : ℝ) * Real.log ((n : ℝ) + 2) ^ 3 :=
    hdefect.trans hmargin
  have htriangle : |rankedTableauInformation (partitionToAll n P) -
      H * Real.sqrt (n : ℝ)| ≤
      |rankedTableauInformation (partitionToAll n P) -
        rankedPaperMayaEnergy (Real.sqrt (n : ℝ)) (partitionToAll n P)| +
      |rankedPaperMayaEnergy (Real.sqrt (n : ℝ)) (partitionToAll n P) -
        H * Real.sqrt (n : ℝ)| := by
    exact abs_sub_le _ _ _
  change plancherelEntropyWindow n < _ at hP
  change poissonEnergyWindow n < _
  have hwindow := poissonEnergyWindow_le_two_thirds hn
  unfold plancherelEntropyWindow at hP
  linarith

/-- The same inclusion on the whole ranked space: only the diagonal-rank part
of the entropy event occurs, and there the rank-matched comparison applies. -/
theorem rankedEntropyBad_subset_energyBad {n : ℕ} (hn : 1 ≤ n) (H : ℝ) :
    rankedEntropyBad H n ⊆ rankedEnergyBad H n := by
  rintro ⟨k, μ⟩ ⟨hrank, hbad⟩
  change k = n at hrank
  subst k
  let P : Nat.Partition n := (partitionYoungDiagramEquiv n).symm μ
  have hbad' : plancherelEntropyWindow n <
      |rankedTableauInformation (partitionToAll n P) - H * Real.sqrt (n : ℝ)| := by
    simpa only [partitionToAll, P, Equiv.apply_symm_apply] using hbad
  have h := partitionToAll_entropyBad_subset_energyBad hn H P ⟨rfl, hbad'⟩
  simpa only [partitionToAll, P, Equiv.apply_symm_apply] using h

/-- Under the rank-conditional law, the diagonal-rank entropy event has exactly
the probability of the canonical standard-tableau exceptional set. -/
theorem measureReal_rankConditional_entropyBad (H : ℝ) (n : ℕ) :
    (rankConditionalMeasure n).real (rankedEntropyBad H n) =
      (canonicalSymmetricSaxlPartitionTable n).plancherelPMF.toMeasure.real
        {P | plancherelEntropyWindow n <
          |tableauInformation (partitionYoungDiagramEquiv n P).1 -
            H * Real.sqrt (n : ℝ)|} := by
  symm
  have h := (measurePreserving_partitionToAll n).measureReal_preimage
    (measurableSet_rankedEntropyBad H n).nullMeasurableSet
  calc
    _ = (canonicalSymmetricSaxlPartitionTable n).plancherelPMF.toMeasure.real
        (partitionToAll n ⁻¹' rankedEntropyBad H n) := by
      congr 1
      ext P
      simp [rankedEntropyBad, rankedTableauInformation, partitionToAll]
    _ = _ := h

end LargestTypicalDegrees.PlancherelMaya
