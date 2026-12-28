/-
The paper's Poissonized Maya energy and its deterministic hook/rank bounds.

The energy is defined from the accepted finite Maya interaction, not from a
new quadratic surrogate.  At `t = sqrt |μ|` it is definitionally identified
with the accepted rescaled Maya energy.  No determinantal-law hypothesis is
used in this file.
-/
import PlancherelMayaLaw
import PoissonHigherMoments
import HookEnergyExact
import MeanTransfer

noncomputable section

open scoped BigOperators Topology NNReal Nat ENNReal Classical
open Finset Filter MeasureTheory

namespace LargestTypicalDegrees.PlancherelMaya

open LargestTypicalDegrees LargestTypicalDegrees.Poissonized

/-- The paper's `Y_t(μ)`.  The last term is exactly twice the particle--hole
logarithmic interaction on the accepted finite Maya box. -/
noncomputable def paperMayaEnergy (t : ℝ) (μ : YoungDiagram) : ℝ :=
  t ^ 2 - 2 * (μ.card : ℝ) * Real.log t +
    mayaLogEnergy μ.card (fun i => (eta μ i : ℝ))

/-- The same energy on the ranked diagram space used by Poissonized
Plancherel measure. -/
noncomputable def rankedPaperMayaEnergy (t : ℝ) (Λ : AllYoungDiagrams) : ℝ :=
  paperMayaEnergy t Λ.2.1

/-- Exact hook-sum formula for the paper's energy. -/
theorem paperMayaEnergy_eq_hook (t : ℝ) (μ : YoungDiagram) :
    paperMayaEnergy t μ = t ^ 2 - 2 * (μ.card : ℝ) * Real.log t +
      2 * ∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2 : ℝ) := by
  rw [paperMayaEnergy, mayaLogEnergy_eta]

/-- At the rank-matched scale, the paper's energy is the accepted rescaled
Maya energy.  This also fixes the logarithmic normalization. -/
theorem paperMayaEnergy_sqrt_eq_rescaledMayaEnergy (μ : YoungDiagram) :
    paperMayaEnergy (Real.sqrt (μ.card : ℝ)) μ = rescaledMayaEnergy μ := by
  rw [paperMayaEnergy_eq_hook, sum_cellSubtype_logHook_eq,
    rescaledMayaEnergy_eq, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.log_sqrt (Nat.cast_nonneg _)]
  ring

/-- A crude but uniform hook bound; its extra factor two is harmless in the
second-moment scale. -/
lemma hookLength_le_two_mul_card (μ : YoungDiagram) {r c : ℕ}
    (hrc : (r, c) ∈ μ) : hookLength μ r c ≤ 2 * μ.card := by
  have hrow : c < μ.rowLen r := μ.mem_iff_lt_rowLen.mp hrc
  have hcol : r < μ.colLen c := μ.mem_iff_lt_colLen.mp hrc
  have hr := rowLen_le_card μ r
  have hc := colLen_le_card μ c
  unfold hookLength
  omega

lemma hookLog_nonneg (μ : YoungDiagram) {r c : ℕ} (hrc : (r, c) ∈ μ) :
    0 ≤ Real.log (hookLength μ r c : ℝ) := by
  apply Real.log_nonneg
  exact_mod_cast (hookLength_pos μ hrc)

lemma hookLog_le_log_two_mul_card_add_one (μ : YoungDiagram) {r c : ℕ}
    (hrc : (r, c) ∈ μ) :
    Real.log (hookLength μ r c : ℝ) ≤
      Real.log ((2 * (μ.card + 1) : ℕ) : ℝ) := by
  apply Real.log_le_log
  · exact_mod_cast hookLength_pos μ hrc
  · exact_mod_cast (show hookLength μ r c ≤ 2 * (μ.card + 1) by
      have h := hookLength_le_two_mul_card μ hrc
      omega)

/-- The full logarithmic hook energy is nonnegative and at most a rank times
a logarithmic rank factor. -/
lemma two_sum_cellSubtype_logHook_nonneg_and_le (μ : YoungDiagram) :
    0 ≤ 2 * ∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2 : ℝ) ∧
    2 * ∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2 : ℝ) ≤
      2 * (μ.card : ℝ) * Real.log ((2 * (μ.card + 1) : ℕ) : ℝ) := by
  have hnonneg : 0 ≤ ∑ rc : μ.cells,
      Real.log (hookLength μ rc.1.1 rc.1.2 : ℝ) := by
    apply Finset.sum_nonneg
    intro rc _hrc
    exact hookLog_nonneg μ rc.property
  have hle : (∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2 : ℝ)) ≤
      ∑ _rc : μ.cells, Real.log ((2 * (μ.card + 1) : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro rc _hrc
    exact hookLog_le_log_two_mul_card_add_one μ rc.property
  have hconst : (∑ _rc : μ.cells, Real.log ((2 * (μ.card + 1) : ℕ) : ℝ)) =
      (μ.card : ℝ) * Real.log ((2 * (μ.card + 1) : ℕ) : ℝ) := by
    simp [YoungDiagram.card, nsmul_eq_mul]
  constructor
  · positivity
  · calc
      2 * ∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2 : ℝ) ≤
          2 * ∑ _rc : μ.cells, Real.log ((2 * (μ.card + 1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = 2 * (μ.card : ℝ) * Real.log ((2 * (μ.card + 1) : ℕ) : ℝ) := by
        rw [hconst]
        ring

/-- Deterministic rank/log-rank majorant for the actual paper energy. -/
theorem abs_paperMayaEnergy_le (t : ℝ) (μ : YoungDiagram) :
    |paperMayaEnergy t μ| ≤
      t ^ 2 + 2 * (μ.card : ℝ) * |Real.log t| +
        2 * (μ.card : ℝ) * Real.log ((2 * (μ.card + 1) : ℕ) : ℝ) := by
  obtain ⟨hhook0, hhook⟩ := two_sum_cellSubtype_logHook_nonneg_and_le μ
  rw [paperMayaEnergy_eq_hook]
  have ht : |t ^ 2| = t ^ 2 := abs_of_nonneg (sq_nonneg t)
  have hn : (0 : ℝ) ≤ (μ.card : ℝ) := by positivity
  have hlin : |-2 * (μ.card : ℝ) * Real.log t| =
      2 * (μ.card : ℝ) * |Real.log t| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hn]
    norm_num
  have hha : |2 * ∑ rc : μ.cells,
      Real.log (hookLength μ rc.1.1 rc.1.2 : ℝ)| =
      2 * ∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2 : ℝ) :=
    abs_of_nonneg hhook0
  calc
    |t ^ 2 - 2 * (μ.card : ℝ) * Real.log t +
        2 * ∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2 : ℝ)| ≤
      |t ^ 2 - 2 * (μ.card : ℝ) * Real.log t| +
        |2 * ∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2 : ℝ)| :=
      abs_add_le _ _
    _ ≤ |t ^ 2| + |-2 * (μ.card : ℝ) * Real.log t| +
        |2 * ∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2 : ℝ)| :=
      add_le_add (by
        simpa only [sub_eq_add_neg, neg_mul] using
          (abs_add_le (t ^ 2) (-2 * (μ.card : ℝ) * Real.log t))) le_rfl
    _ = t ^ 2 + 2 * (μ.card : ℝ) * |Real.log t| +
        2 * ∑ rc : μ.cells, Real.log (hookLength μ rc.1.1 rc.1.2 : ℝ) := by
      rw [ht, hlin, hha]
    _ ≤ t ^ 2 + 2 * (μ.card : ℝ) * |Real.log t| +
        2 * (μ.card : ℝ) * Real.log ((2 * (μ.card + 1) : ℕ) : ℝ) := by
      linarith

end LargestTypicalDegrees.PlancherelMaya
