/-
Actual good-event expansion of the Poisson-scale Maya energy.

The main estimate compares the actual energy with a bounded clipped functional.
The exterior potential sum is retained in the error, so the remaining analytic
estimate at the paper's cutoff is visible in the statement.
-/
import GoodEventActualMaya

noncomputable section

open scoped BigOperators Topology NNReal ENNReal
open Finset Filter MeasureTheory ProbabilityTheory

namespace LargestTypicalDegrees.Concentration

open LargestTypicalDegrees
open LargestTypicalDegrees.RandomizedRounding
open LargestTypicalDegrees.PlancherelMaya

/-- Explicit lag-tail error on the all-interval good event. -/
noncomputable def goodEventTailBound (N J : ℕ) (R : ℝ) : ℝ :=
  (2 * ((2 * N + 1 : ℕ) : ℝ) * R ^ 2) / (J : ℝ)

/-- Full deterministic error in the actual energy/clipped-functional
comparison.  The first term is the exterior contribution. -/
noncomputable def goodEventExpansionError (t : ℝ) (N J : ℕ) (R : ℝ) : ℝ :=
  2 * R * arcsineExteriorPotentialSum t N +
    2 * R * uniformFirstVariationBound +
    Real.log 2 * (2 * R) + goodEventTailBound N J R

/-- **Actual good-event energy expansion.**  On the finite-window event, the
paper's energy agrees with the reference/diagonal expression plus the clipped
quadratic energy, up to the displayed deterministic error. -/
theorem abs_paperMayaEnergy_sub_reference_clipped_le
    {t : ℝ} (ht : 1 ≤ t) (μ : YoungDiagram) {N J : ℕ} {R : ℝ}
    (hrow : μ.rowLen 0 ≤ N) (hcol : μ.colLen 0 ≤ N)
    (hN : (arcsineRoundedLaw t).radius ≤ N) (hNc : N ≤ μ.card)
    (hJ : 1 ≤ J) (hgood : MayaWindowGood (t := t) μ N R) :
    |paperMayaEnergy t μ -
      (profileEnergy (cellBox N) t (smoothedArcsine t) +
        clippedWindowEnergy R hookCoeff (Finset.Icc 2 J) (startBox N)
          (mayaPerturbation μ (smoothedArcsine t)) -
        Real.log 2 * binaryReferenceDiagonal N (smoothedArcsine t))| ≤
      goodEventExpansionError t N J R := by
  have ht0 : 0 < t := by linarith
  have hbox : (arcsineRoundedLaw t).radius ≤ μ.card := hN.trans hNc
  obtain ⟨hx, hsum⟩ := mayaPerturbation_supportBox_arcsine ht0 μ hrow hcol hN hNc
  have hall := allIntervalGood_of_windowGood hx hgood
  have hU := abs_cumulativeDiscrepancy_le_of_allIntervalGood hx hsum hall
  have hexp := paperMayaEnergy_eq_arcsineReference_add_intervalEnergy ht0 μ hbox
  have hdecomp := actual_firstVariation_eq_exterior_add_error ht0 μ hrow hcol hN hNc
  have htotal := totalIntervalEnergy_eq_of_le hNc hx
    (x := mayaPerturbation μ (smoothedArcsine t))
  have hsplit := totalIntervalEnergy_eq_truncated_add_tail hx hsum J
    (x := mayaPerturbation μ (smoothedArcsine t))
  have hclip := clippedWindowEnergy_eq_truncatedIntervalEnergy_of_good
    (N := N) (Finset.Icc 2 J) hall
  have href : profileEnergy (cellBox μ.card) t (smoothedArcsine t) =
      profileEnergy (cellBox N) t (smoothedArcsine t) := by
    apply profileEnergy_cellBox_eq_of_le hNc
    intro i hi
    exact smoothedArcsine_eq_vacuumProfile_of_notMem_cellBox ht0 hN hi
  have hdiag : binaryReferenceDiagonal μ.card (smoothedArcsine t) =
      binaryReferenceDiagonal N (smoothedArcsine t) := by
    rw [binaryReferenceDiagonal_arcsine ht0 hbox,
      binaryReferenceDiagonal_arcsine ht0 hN]
  have hE := abs_arcsineFirstVariationError_le_of_mayaWindowGood
    ht μ hrow hcol hN hNc hgood
  have hlin := abs_binaryReferenceLinear_arcsine_le_of_mayaWindowGood
    ht0 μ hrow hcol hN hNc hgood
  have hW := abs_arcsineExteriorEnergy_le_of_cumulative_bound
    ht0 (mayaPerturbation μ (smoothedArcsine t)) hU
  have htail := abs_totalIntervalEnergy_sub_truncated_le_of_good
    hx hsum hJ hall
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hloglin : |Real.log 2 * binaryReferenceLinear μ.card (smoothedArcsine t)
      (mayaPerturbation μ (smoothedArcsine t))| ≤ Real.log 2 * (2 * R) := by
    rw [abs_mul, abs_of_nonneg hlog2]
    exact mul_le_mul_of_nonneg_left hlin hlog2
  rw [hexp, href, hdiag, ← htotal, hsplit, ← hclip]
  let V := ∑ i ∈ cellBox μ.card,
    truncPotential t (2 * μ.card) (smoothedArcsine t) i *
      mayaPerturbation μ (smoothedArcsine t) i
  let Q := clippedWindowEnergy R hookCoeff (Finset.Icc 2 J) (startBox N)
    (mayaPerturbation μ (smoothedArcsine t))
  let W := arcsineExteriorEnergy t N (mayaPerturbation μ (smoothedArcsine t))
  let E := arcsineFirstVariationError t (2 * μ.card) N
    (mayaPerturbation μ (smoothedArcsine t))
  let L := binaryReferenceLinear μ.card (smoothedArcsine t)
    (mayaPerturbation μ (smoothedArcsine t))
  let T := ∑' h : ℕ, if J < h then hookCoeff h *
    intervalEnergy N h (mayaPerturbation μ (smoothedArcsine t)) else 0
  have hdecompV : -2 * V = W + E := hdecomp
  change |profileEnergy (cellBox N) t (smoothedArcsine t) - 2 * V +
      (Q + T) - Real.log 2 * binaryReferenceDiagonal N (smoothedArcsine t) -
      Real.log 2 * L -
    (profileEnergy (cellBox N) t (smoothedArcsine t) + Q -
      Real.log 2 * binaryReferenceDiagonal N (smoothedArcsine t))| ≤ _
  have halg : profileEnergy (cellBox N) t (smoothedArcsine t) - 2 * V +
        (Q + T) - Real.log 2 * binaryReferenceDiagonal N (smoothedArcsine t) -
        Real.log 2 * L -
      (profileEnergy (cellBox N) t (smoothedArcsine t) + Q -
        Real.log 2 * binaryReferenceDiagonal N (smoothedArcsine t)) =
      -2 * V - Real.log 2 * L + T := by
    ring
  rw [halg, hdecompV]
  have htri : |W + E - Real.log 2 * L + T| ≤
      |W| + |E| + |Real.log 2 * L| + |T| := by
    have h1 := abs_add_le (W + E - Real.log 2 * L) T
    have h2 := abs_add_le (W + E) (-(Real.log 2 * L))
    have h3 := abs_add_le W E
    rw [abs_neg] at h2
    simp only [sub_eq_add_neg] at h1 h2 ⊢
    linarith
  change |W + E - Real.log 2 * L + T| ≤ _
    at htri
  have hW' : |W| ≤ 2 * R * arcsineExteriorPotentialSum t N := hW
  have hE' : |E| ≤ 2 * R * uniformFirstVariationBound := hE
  have hlin' : |Real.log 2 * L| ≤ Real.log 2 * (2 * R) := hloglin
  have htail' : |T| ≤ goodEventTailBound N J R := by
    have heq : totalIntervalEnergy N (mayaPerturbation μ (smoothedArcsine t)) -
        (∑ h ∈ Finset.Icc 2 J, hookCoeff h *
          intervalEnergy N h (mayaPerturbation μ (smoothedArcsine t))) = T := by
      rw [hsplit]
      dsimp [T]
      ring
    rw [← heq]
    exact htail
  unfold goodEventExpansionError
  exact htri.trans (add_le_add (add_le_add (add_le_add hW' hE') hlin') htail')

end LargestTypicalDegrees.Concentration
