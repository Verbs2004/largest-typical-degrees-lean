import TableauModules

/-!
# The branching interface for Specht degrees

A genuine Specht construction has a one-dimensional empty module and its
restriction to the preceding symmetric group is the direct sum of the modules
of all corner deletions.  This file proves the dimension content of that
construction.  It deliberately does not assert the missing group actions or
irreducibility.
-/

open scoped BigOperators
open Finset

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The unique standard tableau count at the empty shape. -/
theorem standardTableauCount_bot : StandardYoungTableau.count (⊥ : YoungDiagram) = 1 := by
  let T : StandardYoungTableau (⊥ : YoungDiagram) :=
    { entry := fun x => (Finset.notMem_empty x.1 x.2).elim
      bijective := by
        constructor
        · intro x
          exact (Finset.notMem_empty x.1 x.2).elim
        · intro y
          exact Fin.elim0 y
      monotone := by
        intro x
        exact (Finset.notMem_empty x.1 x.2).elim }
  rw [StandardYoungTableau.count, Fintype.card_eq_one_iff]
  refine ⟨T, ?_⟩
  intro U
  apply StandardYoungTableau.ext
  funext x
  exact (Finset.notMem_empty x.1 x.2).elim

/-- Numeric corner-branching law for a degree function on all Young diagrams. -/
structure CornerDegreeLaw where
  degree : YoungDiagram → ℕ
  degree_empty : degree ⊥ = 1
  degree_branching : ∀ (μ : YoungDiagram) {k : ℕ},
    μ.colLen 0 ≤ k → 0 < μ.card →
      degree μ = ∑ r : {r : Fin k // cornerRow μ r}, degree (removeCorner μ r.property)

namespace CornerDegreeLaw

variable (D : CornerDegreeLaw)

/-- A degree satisfying corner branching is exactly the standard-tableau
count.  This is the induction underlying the Specht dimension identification. -/
theorem degree_eq_standardTableauCount (μ : YoungDiagram) :
    D.degree μ = StandardYoungTableau.count μ := by
  generalize hn : μ.card = n
  induction n using Nat.strong_induction_on generalizing μ with
  | h n ih =>
      by_cases hn0 : n = 0
      · have hμ : μ = ⊥ := by
          apply YoungDiagram.ext
          exact Finset.card_eq_zero.mp (hn.trans hn0)
        subst μ
        rw [D.degree_empty, standardTableauCount_bot]
      · have hc : 0 < μ.card := by omega
        rw [D.degree_branching μ (k := μ.colLen 0) le_rfl hc,
          StandardYoungTableau.count_eq_sum_removeCorner μ le_rfl hc]
        apply Finset.sum_congr rfl
        intro r hr
        apply ih (removeCorner μ r.property).card
        · rw [removeCorner_card]
          omega
        · rfl

/-- The same degree identification using ordinary partitions as indices. -/
theorem degree_eq_partitionStandardTableauCount {n : ℕ} (P : Nat.Partition n) :
    D.degree (partitionYoungDiagramEquiv n P).1 = partitionStandardTableauCount P :=
  D.degree_eq_standardTableauCount (partitionYoungDiagramEquiv n P).1

/-- Hook-length product formula for every degree with corner branching. -/
theorem degree_mul_hookProduct (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 ≤ k) :
    D.degree μ * hookProduct μ = μ.card.factorial := by
  rw [D.degree_eq_standardTableauCount]
  exact standardTableauCount_mul_hookProduct μ hk

/-- Quotient hook-length formula for every degree with corner branching. -/
theorem degree_eq_hook_quotient (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 ≤ k) :
    (D.degree μ : ℚ) = (μ.card.factorial : ℚ) / (hookProduct μ : ℚ) := by
  rw [D.degree_eq_standardTableauCount]
  exact standardTableauCount_eq_hook_quotient μ hk

/-- Conjugate shapes have the same degree. -/
theorem degree_transpose (μ : YoungDiagram) : D.degree μ.transpose = D.degree μ := by
  rw [D.degree_eq_standardTableauCount, D.degree_eq_standardTableauCount,
    standardTableauCount_transpose]

end CornerDegreeLaw

/-- A family of finite-dimensional complex vector spaces with the empty and
corner-branching linear equivalences expected of Specht modules. -/
structure CornerBranchingSystem where
  space : YoungDiagram → Type
  addGroup : ∀ μ, AddCommGroup (space μ)
  module : ∀ μ, Module ℂ (space μ)
  finiteDimensional : ∀ μ, FiniteDimensional ℂ (space μ)
  empty : space ⊥ ≃ₗ[ℂ] ℂ
  branching : ∀ (μ : YoungDiagram) {k : ℕ},
    μ.colLen 0 ≤ k → 0 < μ.card →
      space μ ≃ₗ[ℂ]
        ((r : {r : Fin k // cornerRow μ r}) → space (removeCorner μ r.property))

namespace CornerBranchingSystem

variable (S : CornerBranchingSystem)

local instance (μ : YoungDiagram) : AddCommGroup (S.space μ) := S.addGroup μ
local instance (μ : YoungDiagram) : Module ℂ (S.space μ) := S.module μ
local instance (μ : YoungDiagram) : FiniteDimensional ℂ (S.space μ) :=
  S.finiteDimensional μ

/-- The numeric degree law of a linear branching system. -/
noncomputable def toCornerDegreeLaw : CornerDegreeLaw where
  degree μ := Module.finrank ℂ (S.space μ)
  degree_empty := by
    exact S.empty.finrank_eq.trans (Module.finrank_self ℂ)
  degree_branching μ k hk hc := by
    rw [(S.branching μ hk hc).finrank_eq, Module.finrank_pi_fintype]

/-- Every linear corner-branching system has the standard-tableau dimensions. -/
theorem finrank_space_eq_standardTableauCount (μ : YoungDiagram) :
    Module.finrank ℂ (S.space μ) = StandardYoungTableau.count μ :=
  S.toCornerDegreeLaw.degree_eq_standardTableauCount μ

/-- Dimension formula for an ordinary partition in a linear branching system. -/
theorem finrank_space_eq_partitionStandardTableauCount {n : ℕ} (P : Nat.Partition n) :
    Module.finrank ℂ (S.space (partitionYoungDiagramEquiv n P).1) =
      partitionStandardTableauCount P :=
  S.finrank_space_eq_standardTableauCount (partitionYoungDiagramEquiv n P).1

end CornerBranchingSystem

end

end LargestTypicalDegrees
