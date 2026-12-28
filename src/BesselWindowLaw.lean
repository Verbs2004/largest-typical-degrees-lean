/-
Actual finite-window determinantal laws for the BOO Bessel kernel.

The bilateral Bessel Gram identity splits into zero, positive, and negative
frequencies.  The positive part is the BOO kernel and the other two parts give a
positive-semidefinite complement.  Thus every finite Bessel compression is a
contraction and has the canonical varying-cardinality law constructed above.
No Poissonized Plancherel identification or infinite-volume limit is asserted.
-/
import FiniteWindowConsistency
import InfiniteGram
import BesselProjectionIdempotence

set_option maxHeartbeats 100000

open scoped BigOperators Matrix ENNReal
open Finset MeasureTheory

namespace LargestTypicalDegrees

open Concentration

/-- The summand in the full bilateral Bessel Gram sum. -/
noncomputable def besselFullTerm (p q : ℤ) (x : ℝ) (k : ℤ) : ℝ :=
  besselJZ (k + p) x * besselJZ (k + q) x

lemma summable_besselFullTerm (p q : ℤ) (x : ℝ) :
    Summable (besselFullTerm p q x) := by
  exact summable_besselJZ_mul_add_add p q x

/-- The full bilateral sum is the Kronecker delta. -/
theorem tsum_besselFullTerm (p q : ℤ) (x : ℝ) :
    (∑' k, besselFullTerm p q x k) = if p = q then 1 else 0 := by
  calc
    (∑' k, besselFullTerm p q x k) = besselGram (q - p) x := by
      rw [← tsum_besselGram_shift p (q - p) x]
      apply tsum_congr
      intro k
      simp only [besselFullTerm]
      congr 2 <;> ring
    _ = if q - p = 0 then 1 else 0 := besselGram_eq_delta (q - p) x
    _ = if p = q then 1 else 0 := by
      by_cases h : p = q
      · subst q; simp
      · have hpq : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
        simp [h, hpq]

/-- The positive-frequency part of the full Bessel Gram sum. -/
noncomputable def besselPositivePart (p q : ℤ) (x : ℝ) : ℝ :=
  ∑' a : ℕ, besselFullTerm p q x (Int.ofNat (a + 1))

/-- The negative-frequency part of the full Bessel Gram sum. -/
noncomputable def besselNegativePart (p q : ℤ) (x : ℝ) : ℝ :=
  ∑' a : ℕ, besselFullTerm p q x (Int.negSucc a)

lemma besselPositivePart_eq_projection (p q : ℤ) (x : ℝ) :
    besselPositivePart p q x = besselProjectionX p q x := by
  unfold besselPositivePart besselProjectionX besselFullTerm besselTail
  apply tsum_congr
  intro a
  congr 2 <;> simp only [Int.ofNat_eq_natCast] <;> push_cast <;> ring

lemma summable_besselFullTerm_ofNat (p q : ℤ) (x : ℝ) :
    Summable (fun a : ℕ => besselFullTerm p q x (Int.ofNat a)) := by
  exact (summable_besselFullTerm p q x).comp_injective Int.ofNat_injective

lemma summable_besselFullTerm_negSucc (p q : ℤ) (x : ℝ) :
    Summable (fun a : ℕ => besselFullTerm p q x (Int.negSucc a)) := by
  apply (summable_besselFullTerm p q x).comp_injective
  intro a b hab
  exact Int.negSucc.inj hab

/-- Zero, positive, and negative frequencies decompose the identity kernel. -/
theorem bessel_gram_decomposition (p q : ℤ) (x : ℝ) :
    besselProjectionX p q x + besselFullTerm p q x 0 + besselNegativePart p q x =
      if p = q then 1 else 0 := by
  have hnonneg := summable_besselFullTerm_ofNat p q x
  have hneg := summable_besselFullTerm_negSucc p q x
  have hsplit : (∑' s : ℕ ⊕ ℕ,
      besselFullTerm p q x (Equiv.intEquivNatSumNat.symm s)) =
      (∑' a : ℕ, besselFullTerm p q x (Int.ofNat a)) +
        ∑' a : ℕ, besselFullTerm p q x (Int.negSucc a) := by
    exact Summable.tsum_sum
      (f := fun s : ℕ ⊕ ℕ => besselFullTerm p q x (Equiv.intEquivNatSumNat.symm s))
      hnonneg hneg
  calc
    besselProjectionX p q x + besselFullTerm p q x 0 + besselNegativePart p q x =
        besselPositivePart p q x + besselFullTerm p q x 0 +
          besselNegativePart p q x := by rw [besselPositivePart_eq_projection]
    _ = (∑' a : ℕ, besselFullTerm p q x (Int.ofNat a)) +
          ∑' a : ℕ, besselFullTerm p q x (Int.negSucc a) := by
      rw [hnonneg.tsum_eq_zero_add]
      unfold besselPositivePart besselNegativePart
      ring_nf
    _ = ∑' s : ℕ ⊕ ℕ, besselFullTerm p q x (Equiv.intEquivNatSumNat.symm s) := hsplit.symm
    _ = ∑' k, besselFullTerm p q x k := Equiv.intEquivNatSumNat.symm.tsum_eq _
    _ = if p = q then 1 else 0 := by exact tsum_besselFullTerm p q x

/-- The positive Bessel tail as a row of an infinite Gram factor. -/
noncomputable def besselWindowTailFactor (I : Finset ℤ) (x : ℝ) (i : I) (a : ℕ) : ℝ :=
  besselTail i.1 x a

/-- The negative Bessel tail as a row of an infinite Gram factor. -/
noncomputable def besselWindowNegativeFactor (I : Finset ℤ) (x : ℝ) (i : I) (a : ℕ) : ℝ :=
  besselJZ (Int.negSucc a + i.1) x

/-- The actual finite-window BOO Bessel kernel. -/
noncomputable def besselWindowKernel (I : Finset ℤ) (x : ℝ) : Matrix I I ℝ :=
  fun i j => besselProjectionX i.1 j.1 x

/-- Rank-one zero-frequency contribution to the complementary kernel. -/
noncomputable def besselWindowZeroKernel (I : Finset ℤ) (x : ℝ) : Matrix I I ℝ :=
  Matrix.vecMulVec (fun i => besselJZ i.1 x) (fun i => besselJZ i.1 x)

/-- Negative-frequency contribution to the complementary kernel. -/
noncomputable def besselWindowNegativeKernel (I : Finset ℤ) (x : ℝ) : Matrix I I ℝ :=
  fun i j => besselNegativePart i.1 j.1 x

lemma besselWindowKernel_eq_infiniteGram (I : Finset ℤ) (x : ℝ) :
    besselWindowKernel I x = infiniteGramMatrix (besselWindowTailFactor I x) := rfl

lemma summable_besselWindowTailFactor (I : Finset ℤ) (x : ℝ) (i j : I) :
    Summable (fun a => besselWindowTailFactor I x i a * besselWindowTailFactor I x j a) := by
  exact summable_besselTail_mul i.1 j.1 x


/-- Positive semidefiniteness of every finite BOO Bessel compression. -/
theorem besselWindowKernel_posSemidef (I : Finset ℤ) (x : ℝ) :
    (besselWindowKernel I x).PosSemidef := by
  rw [besselWindowKernel_eq_infiniteGram]
  exact infiniteGramMatrix_posSemidef (summable_besselWindowTailFactor I x)

lemma besselWindowZeroKernel_posSemidef (I : Finset ℤ) (x : ℝ) :
    (besselWindowZeroKernel I x).PosSemidef := by
  unfold besselWindowZeroKernel
  simpa only [star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star (fun i : I => besselJZ i.1 x)

lemma besselWindowNegativeKernel_posSemidef (I : Finset ℤ) (x : ℝ) :
    (besselWindowNegativeKernel I x).PosSemidef := by
  have hf : besselWindowNegativeKernel I x =
      infiniteGramMatrix (besselWindowNegativeFactor I x) := rfl
  rw [hf]
  apply infiniteGramMatrix_posSemidef
  intro i j
  exact summable_besselFullTerm_negSucc i.1 j.1 x

/-- The complementary Bessel kernel is the sum of its zero and negative
frequency contributions. -/
theorem besselWindowKernel_add_zero_add_negative (I : Finset ℤ) (x : ℝ) :
    besselWindowKernel I x + besselWindowZeroKernel I x + besselWindowNegativeKernel I x = 1 := by
  ext i j
  have h := bessel_gram_decomposition i.1 j.1 x
  by_cases hij : i = j
  · subst j
    simpa [besselWindowKernel, besselWindowZeroKernel, besselWindowNegativeKernel,
      besselFullTerm, Matrix.vecMulVec_apply, Matrix.one_apply] using h
  · have hv : i.1 ≠ j.1 := fun hh => hij (Subtype.ext hh)
    simpa [besselWindowKernel, besselWindowZeroKernel, besselWindowNegativeKernel,
      besselFullTerm, Matrix.vecMulVec_apply, Matrix.one_apply, hij, hv] using h

theorem one_sub_besselWindowKernel (I : Finset ℤ) (x : ℝ) :
    1 - besselWindowKernel I x = besselWindowZeroKernel I x + besselWindowNegativeKernel I x := by
  apply sub_eq_iff_eq_add.mpr
  rw [← besselWindowKernel_add_zero_add_negative I x]
  abel

/-- The complementary finite Bessel compression is positive semidefinite. -/
theorem one_sub_besselWindowKernel_posSemidef (I : Finset ℤ) (x : ℝ) :
    (1 - besselWindowKernel I x).PosSemidef := by
  rw [one_sub_besselWindowKernel]
  exact (besselWindowZeroKernel_posSemidef I x).add
    (besselWindowNegativeKernel_posSemidef I x)

/-- **Canonical actual finite-window BOO determinantal law.** -/
noncomputable def besselWindowPMF (I : Finset ℤ) (x : ℝ) : PMF (Finset I) :=
  contractionPMF (besselWindowKernel I x) (besselWindowKernel_posSemidef I x)
    (one_sub_besselWindowKernel_posSemidef I x)

/-- **Finite-window BOO generating determinant.** -/
theorem hasProjectionGenerating_besselWindow (I : Finset ℤ) (x : ℝ) :
    HasProjectionGenerating (besselWindowPMF I x) (besselWindowKernel I x) :=
  hasProjectionGenerating_contraction _ _ _

/-- Required-site correlations of the actual Bessel-window law. -/
theorem pmfMeasureReal_required_besselWindow (I : Finset ℤ) (x : ℝ)
    [MeasurableSpace (Finset I)] [MeasurableSingletonClass (Finset I)] (A : Finset I) :
    (besselWindowPMF I x).toMeasure.real {s | A ⊆ s} =
      principalMinor (besselWindowKernel I x) A :=
  pmfMeasureReal_required_contraction _ _ _ A

/-- Mixed correlations of the actual Bessel-window law. -/
theorem pmfMeasureReal_mixed_besselWindow (I : Finset ℤ) (x : ℝ)
    [MeasurableSpace (Finset I)] [MeasurableSingletonClass (Finset I)]
    {A B : Finset I} (hAB : Disjoint A B) :
    (besselWindowPMF I x).toMeasure.real {s | A ⊆ s ∧ Disjoint s B} =
      (projectionCorrelationMatrix (besselWindowKernel I x) A B).det :=
  pmfMeasureReal_mixed_contraction _ _ _ hAB

end LargestTypicalDegrees
