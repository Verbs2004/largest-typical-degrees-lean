/-
Cross-quadrant evaluation of the conjugated Bessel commutator energy.
-/
import BesselLagFourierCommutator

open scoped BigOperators Topology Nat Real Complex lp ENNReal
open Filter MeasureTheory

namespace LargestTypicalDegrees

lemma besselJZ_neg_sq (z : ℤ) (x : ℝ) :
    besselJZ (-z) x ^ 2 = besselJZ z x ^ 2 := by
  cases z with
  | ofNat n =>
      change besselJZ (-(n : ℤ)) x ^ 2 = besselJ n x ^ 2
      rw [besselJZ_neg_natCast]
      simp only [mul_pow]
      rw [← pow_mul]
      simp [mul_comm]
  | negSucc n =>
      rw [show -Int.negSucc n = ((n + 1 : ℕ) : ℤ) by simp [Int.negSucc_eq]]
      rw [PlancherelMaya.besselJZ_negSucc_sq]
      rfl

/-- The negative/positive cross quadrant. -/
def besselNegPosQuadrant : Set (ℤ × ℤ) := {p | p.1 < 0 ∧ 0 ≤ p.2}

/-- The positive/negative cross quadrant. -/
def besselPosNegQuadrant : Set (ℤ × ℤ) := {p | 0 ≤ p.1 ∧ p.2 < 0}

noncomputable def besselNegPosEnergy (a : ℝ) : ℤ × ℤ → ℝ :=
  besselNegPosQuadrant.indicator (fun p => besselJZ (p.1 - p.2) a ^ 2)

noncomputable def besselPosNegEnergy (a : ℝ) : ℤ × ℤ → ℝ :=
  besselPosNegQuadrant.indicator (fun p => besselJZ (p.1 - p.2) a ^ 2)

/-- Coordinates in the negative/positive quadrant. -/
def besselNegPosEquiv : (ℕ × ℕ) ≃ besselNegPosQuadrant where
  toFun p := ⟨(Int.negSucc p.1, (p.2 : ℤ)), Int.negSucc_lt_zero _, by positivity⟩
  invFun p := ((-p.1.1 - 1).toNat, p.1.2.toNat)
  left_inv p := by
    apply Prod.ext
    · change (-Int.negSucc p.1 - 1).toNat = p.1
      have hnon : 0 ≤ -Int.negSucc p.1 - 1 := by
        simp only [Int.negSucc_eq]
        omega
      have h' : ((-Int.negSucc p.1 - 1).toNat : ℤ) = p.1 := by
        rw [Int.toNat_of_nonneg hnon]
        omega
      exact_mod_cast h'
    · simp
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change Int.negSucc ((-p.1.1 - 1).toNat) = p.1.1
      have hnon : 0 ≤ -p.1.1 - 1 := by
        have hp := p.2.1
        omega
      rw [Int.negSucc_eq, Int.toNat_of_nonneg hnon]
      have hp := p.2.1
      omega
    · change ((p.1.2.toNat : ℕ) : ℤ) = p.1.2
      exact Int.toNat_of_nonneg p.2.2

/-- The triangular Bessel array sums to the weighted positive-order series. -/
lemma tsum_besselTriangle (a : ℝ) :
    (∑' p : ℕ × ℕ, besselJ (p.1 + p.2 + 1) a ^ 2) =
      ∑' k : ℕ, (k + 1 : ℝ) * besselJ (k + 1) a ^ 2 := by
  let G : (Σ k : ℕ, Fin (k + 1)) → ℝ := fun q => besselJ (q.1 + 1) a ^ 2
  have hG : Summable G := by
    apply (summable_sigma_of_nonneg
      (fun q => sq_nonneg (besselJ (q.1 + 1) a))).2
    refine ⟨fun k => hasSum_fintype _ |>.summable, ?_⟩
    apply (summable_besselJ_weighted_sq a).congr
    intro k
    rw [tsum_fintype]
    simp [G]
  calc
    (∑' p : ℕ × ℕ, besselJ (p.1 + p.2 + 1) a ^ 2) = ∑' q, G q :=
      PlancherelMaya.besselTriangleEquiv.tsum_eq G
    _ = ∑' k : ℕ, ∑' r : Fin (k + 1), G ⟨k, r⟩ :=
      hG.tsum_sigma' (fun k => hasSum_fintype _ |>.summable)
    _ = ∑' k : ℕ, (k + 1 : ℝ) * besselJ (k + 1) a ^ 2 := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      simp [G]

lemma summable_besselNegPosEnergy (a : ℝ) : Summable (besselNegPosEnergy a) := by
  rw [besselNegPosEnergy, ← summable_subtype_iff_indicator]
  apply (besselNegPosEquiv.summable_iff).1
  apply (PlancherelMaya.summable_besselTriangle a).congr
  intro p
  symm
  change besselJZ (Int.negSucc p.1 - (p.2 : ℤ)) a ^ 2 = _
  rw [show Int.negSucc p.1 - (p.2 : ℤ) = Int.negSucc (p.1 + p.2) by
    simp only [Int.negSucc_eq]
    push_cast
    ring]
  exact PlancherelMaya.besselJZ_negSucc_sq _ _

lemma tsum_besselNegPosEnergy (a : ℝ) :
    (∑' p, besselNegPosEnergy a p) = besselT0 a := by
  rw [besselNegPosEnergy, ← tsum_subtype]
  calc
    (∑' p : besselNegPosQuadrant, besselJZ (p.1.1 - p.1.2) a ^ 2) =
        ∑' p : ℕ × ℕ, besselJ (p.1 + p.2 + 1) a ^ 2 := by
      rw [← besselNegPosEquiv.tsum_eq]
      apply tsum_congr
      intro p
      change besselJZ (Int.negSucc p.1 - (p.2 : ℤ)) a ^ 2 = _
      rw [show Int.negSucc p.1 - (p.2 : ℤ) = Int.negSucc (p.1 + p.2) by
        simp only [Int.negSucc_eq]
        push_cast
        ring]
      exact PlancherelMaya.besselJZ_negSucc_sq _ _
    _ = ∑' k : ℕ, (k + 1 : ℝ) * besselJ (k + 1) a ^ 2 := tsum_besselTriangle a
    _ = besselT0 a := besselT0_eq_weighted_sum a

lemma besselPosNegEnergy_eq_swap (a : ℝ) (p : ℤ × ℤ) :
    besselPosNegEnergy a p = besselNegPosEnergy a p.swap := by
  by_cases hi : 0 ≤ p.1 <;> by_cases hj : p.2 < 0
  all_goals simp only [besselPosNegEnergy, besselNegPosEnergy,
    besselPosNegQuadrant, besselNegPosQuadrant, Set.indicator_apply,
    Set.mem_setOf_eq, Prod.fst_swap, Prod.snd_swap]
  all_goals simp only [hi, hj]
  all_goals try simp
  rw [show p.2 - p.1 = -(p.1 - p.2) by ring, besselJZ_neg_sq]

lemma summable_besselPosNegEnergy (a : ℝ) : Summable (besselPosNegEnergy a) := by
  have h := ((Equiv.prodComm ℤ ℤ).summable_iff).2 (summable_besselNegPosEnergy a)
  apply h.congr
  intro p
  exact (besselPosNegEnergy_eq_swap a p).symm

lemma tsum_besselPosNegEnergy (a : ℝ) :
    (∑' p, besselPosNegEnergy a p) = besselT0 a := by
  calc
    _ = ∑' p, besselNegPosEnergy a p.swap := tsum_congr (besselPosNegEnergy_eq_swap a)
    _ = ∑' p, besselNegPosEnergy a p := (Equiv.prodComm ℤ ℤ).tsum_eq _
    _ = besselT0 a := tsum_besselNegPosEnergy a

/-- Energy on both cross quadrants. -/
noncomputable def besselCrossEnergy (a : ℝ) : ℤ × ℤ → ℝ :=
  fun p => besselNegPosEnergy a p + besselPosNegEnergy a p

lemma summable_besselCrossEnergy (a : ℝ) : Summable (besselCrossEnergy a) :=
  (summable_besselNegPosEnergy a).add (summable_besselPosNegEnergy a)

lemma tsum_besselCrossEnergy (a : ℝ) :
    (∑' p, besselCrossEnergy a p) = 2 * besselT0 a := by
  rw [show (∑' p, besselCrossEnergy a p) =
    (∑' p, besselNegPosEnergy a p) + ∑' p, besselPosNegEnergy a p by
      exact (summable_besselNegPosEnergy a).tsum_add (summable_besselPosNegEnergy a)]
  rw [tsum_besselNegPosEnergy, tsum_besselPosNegEnergy]
  ring

lemma besselConjugatedCommutator_norm_sq (t u : ℝ) (p : ℤ × ℤ) :
    ‖besselConjugatedCommutator t u (lpCoord p.2) p.1‖ ^ 2 =
      besselCrossEnergy (PoissonMean.poissonArgument t u) p := by
  rw [besselConjugatedCommutator_coord]
  have hi' : p.1 < 0 ↔ ¬0 ≤ p.1 := not_le.symm
  have hj' : p.2 < 0 ↔ ¬0 ≤ p.2 := not_le.symm
  by_cases hi : 0 ≤ p.1 <;> by_cases hj : 0 ≤ p.2
  all_goals simp only [besselCrossEnergy, besselNegPosEnergy, besselPosNegEnergy,
    besselNegPosQuadrant, besselPosNegQuadrant, Set.indicator_apply,
    Set.mem_setOf_eq, hi', hj', hi, hj]
  all_goals simp [norm_mul, norm_besselConjugateKernel, Real.norm_eq_abs, sq_abs]

lemma summable_besselConjugatedCommutator_norm_sq (t u : ℝ) :
    Summable (fun p : ℤ × ℤ =>
      ‖besselConjugatedCommutator t u (lpCoord p.2) p.1‖ ^ 2) := by
  apply (summable_besselCrossEnergy (PoissonMean.poissonArgument t u)).congr
  intro p
  exact (besselConjugatedCommutator_norm_sq t u p).symm

lemma tsum_besselConjugatedCommutator_norm_sq (t u : ℝ) :
    (∑' p : ℤ × ℤ, ‖besselConjugatedCommutator t u (lpCoord p.2) p.1‖ ^ 2) =
      2 * besselT0 (PoissonMean.poissonArgument t u) := by
  calc
    _ = ∑' p, besselCrossEnergy (PoissonMean.poissonArgument t u) p :=
      tsum_congr (besselConjugatedCommutator_norm_sq t u)
    _ = _ := tsum_besselCrossEnergy _

end LargestTypicalDegrees
