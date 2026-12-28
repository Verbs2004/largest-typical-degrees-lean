import BinarySturmian
import GeneralArcsineHookDensity

/-!
# Open bad-window events on the local compact space

A two-value window can fail only after crossing an integer in its reference
mean.  Stratifying by that integer makes the failure event open.  This is the
topological form needed by the Portmanteau theorem.
-/

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BigOperators Pointwise

namespace LargestTypicalDegrees

/-- Positions in the fixed compact observation window `[-C,C]`. -/
abbrev LocalPosition (C : ℝ) := Set.Icc (-C) C

/-- A finite interval sum in a binary configuration. -/
def binaryIntervalSum (ω : BinaryConfiguration) (r : ℤ) (h : ℕ) : ℤ :=
  ∑ i ∈ Finset.Ico r (r + (h : ℤ)), binaryToEta ω i

lemma continuous_binaryIntervalSum (r : ℤ) (h : ℕ) :
    Continuous (fun ω : BinaryConfiguration => binaryIntervalSum ω r h) := by
  apply continuous_finset_sum
  intro i hi
  have hcast : Continuous (fun v : Fin 2 => ((v : ℕ) : ℤ)) := continuous_of_discreteTopology
  exact hcast.comp (continuous_apply i)

/-- The open event on which a binary window fails its two-value condition at a
reference mean separated from the integers. -/
def binaryBadWindowSet (C : ℝ) (p : ℝ → ℝ) (r : ℤ) (h : ℕ) (κ δ : ℝ) :
    Set (LocalPosition C × BinaryConfiguration) :=
  ⋃ k : ℤ, {z |
    |(z.1 : ℝ)| < 2 - κ ∧
    δ < integerDist ((h : ℝ) * p z.1) ∧
    (k : ℝ) < (h : ℝ) * p z.1 ∧
    (h : ℝ) * p z.1 < ((k + 1 : ℤ) : ℝ) ∧
    binaryIntervalSum z.2 r h ≠ k ∧
    binaryIntervalSum z.2 r h ≠ k + 1 }

lemma isOpen_binaryBadWindowSet {C : ℝ} {p : ℝ → ℝ} (hp : Continuous p)
    (r : ℤ) (h : ℕ) (κ δ : ℝ) : IsOpen (binaryBadWindowSet C p r h κ δ) := by
  apply isOpen_iUnion
  intro k
  have hx : Continuous (fun z : LocalPosition C × BinaryConfiguration => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hp' : Continuous (fun z : LocalPosition C × BinaryConfiguration => p z.1) := hp.comp hx
  have hm : Continuous (fun z : LocalPosition C × BinaryConfiguration => (h : ℝ) * p z.1) :=
    continuous_const.mul hp'
  have hs : Continuous (fun z : LocalPosition C × BinaryConfiguration =>
      binaryIntervalSum z.2 r h) := (continuous_binaryIntervalSum r h).comp continuous_snd
  have h₁ : IsOpen {z : LocalPosition C × BinaryConfiguration | |(z.1 : ℝ)| < 2 - κ} :=
    isOpen_lt (continuous_abs.comp hx) continuous_const
  have h₂ : IsOpen {z : LocalPosition C × BinaryConfiguration |
      δ < integerDist ((h : ℝ) * p z.1)} :=
    isOpen_lt continuous_const (continuous_integerDist.comp hm)
  have h₃ : IsOpen {z : LocalPosition C × BinaryConfiguration |
      (k : ℝ) < (h : ℝ) * p z.1} := isOpen_lt continuous_const hm
  have h₄ : IsOpen {z : LocalPosition C × BinaryConfiguration |
      (h : ℝ) * p z.1 < ((k + 1 : ℤ) : ℝ)} := isOpen_lt hm continuous_const
  have h₅ : IsOpen {z : LocalPosition C × BinaryConfiguration |
      binaryIntervalSum z.2 r h ≠ k} := (isClosed_eq hs continuous_const).isOpen_compl
  have h₆ : IsOpen {z : LocalPosition C × BinaryConfiguration |
      binaryIntervalSum z.2 r h ≠ k + 1} := (isClosed_eq hs continuous_const).isOpen_compl
  exact h₁.inter (h₂.inter (h₃.inter (h₄.inter (h₅.inter h₆))))

lemma mem_binaryBadWindowSet_iff {C : ℝ} {p : ℝ → ℝ} (r : ℤ) (h : ℕ) (κ δ : ℝ) (hδ0 : 0 < δ)
    (z : LocalPosition C × BinaryConfiguration) :
    z ∈ binaryBadWindowSet C p r h κ δ ↔
      |(z.1 : ℝ)| < 2 - κ ∧
      δ < integerDist ((h : ℝ) * p z.1) ∧
      binaryToEta z.2 ∉ twoValueEvent (p z.1) r h := by
  constructor
  · intro hz
    simp only [binaryBadWindowSet, Set.mem_iUnion, Set.mem_setOf_eq] at hz
    obtain ⟨k, hx, hδ, hklo, hkhi, hs₀, hs₁⟩ := hz
    change (k : ℝ) < ((h : ℝ) * p z.1) at hklo
    change ((h : ℝ) * p z.1) < ((k + 1 : ℤ) : ℝ) at hkhi
    change δ < integerDist ((h : ℝ) * p z.1) at hδ
    have hkhi' : ((h : ℝ) * p z.1) < (k : ℝ) + 1 := by simpa only [Int.cast_add, Int.cast_one] using hkhi
    have hfloor : ⌊((h : ℝ) * p z.1)⌋ = k := Int.floor_eq_iff.mpr ⟨hklo.le, hkhi'⟩
    have hceil : ⌈((h : ℝ) * p z.1)⌉ = k + 1 := by
      rw [Int.ceil_eq_iff]
      constructor
      · simpa using hklo
      · simpa only [Int.cast_add, Int.cast_one] using hkhi'.le
    refine ⟨hx, hδ, ?_⟩
    simp only [twoValueEvent, Set.mem_setOf_eq, binaryIntervalSum, hfloor, hceil]
    exact fun hgood => hgood.elim hs₀ hs₁
  · rintro ⟨hx, hδ, hbad⟩
    change δ < integerDist ((h : ℝ) * p z.1) at hδ
    have hm : ((h : ℝ) * p z.1) ∉ Set.range Int.cast := by
      intro hm
      obtain ⟨k, hk⟩ := hm
      have hr : round ((h : ℝ) * p z.1) = k := by rw [← hk]; simp
      have hzero : integerDist ((h : ℝ) * p z.1) = 0 := by rw [integerDist, hr, ← hk]; simp
      rw [hzero] at hδ
      linarith
    have hceil : ⌈((h : ℝ) * p z.1)⌉ = ⌊((h : ℝ) * p z.1)⌋ + 1 := (Int.ceil_eq_floor_add_one_iff_notMem ((h : ℝ) * p z.1)).mpr hm
    have hfloorlt : ((⌊((h : ℝ) * p z.1)⌋ : ℤ) : ℝ) < ((h : ℝ) * p z.1) := by
      apply lt_of_le_of_ne (Int.floor_le ((h : ℝ) * p z.1))
      intro heq
      exact hm ⟨⌊((h : ℝ) * p z.1)⌋, heq⟩
    have hfloorceil : binaryIntervalSum z.2 r h ≠ ⌊((h : ℝ) * p z.1)⌋ ∧
        binaryIntervalSum z.2 r h ≠ ⌊((h : ℝ) * p z.1)⌋ + 1 := by
      simpa only [twoValueEvent, Set.mem_setOf_eq, binaryIntervalSum, hceil, not_or] using hbad
    simp only [binaryBadWindowSet, Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨⌊((h : ℝ) * p z.1)⌋, hx, hδ, hfloorlt, ?_, hfloorceil.1, hfloorceil.2⟩
    simpa only [Int.cast_add, Int.cast_one] using Int.lt_floor_add_one ((h : ℝ) * p z.1)

end LargestTypicalDegrees
