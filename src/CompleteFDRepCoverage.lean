import ExtremeTableaux
import CompleteFDRepTable

/-!
# Coverage of the complete finite-representation families

The cardinality and orthogonality hypotheses of `CompleteFDRepData` imply that
every simple complex representation occurs, uniquely up to isomorphism.  This
is the representation-theoretic completeness statement needed to place the
trivial and sign representations at canonical partition indices.
-/

noncomputable section

open scoped BigOperators Classical
open Finset CategoryTheory

namespace LargestTypicalDegrees

namespace CompleteFDRepData

variable {G : Type*} [Group G] [Fintype G]
variable (D : CompleteFDRepData G) (hG : Ambivalent G)

local instance : Fintype D.Index := D.fintypeIndex
local instance (a : D.Index) : Simple (D.rep a) := D.simple a

include hG

/-- Complex-valued regular-character identity for a complete simple family. -/
theorem regular_complex (x : G) :
    ∑ a : D.Index, (Module.finrank ℂ (D.rep a) : ℂ) * (D.rep a).character x =
      if x = 1 then (Nat.card G : ℂ) else 0 := by
  have h := D.regular hG x
  apply_fun (fun r : ℝ => (r : ℂ)) at h
  push_cast at h
  simp_rw [D.ofReal_re_character hG] at h
  rw [apply_ite (fun r : ℝ => (r : ℂ))] at h
  simpa only [Complex.ofReal_zero, Complex.ofReal_natCast] using h

/-- Every simple complex representation is isomorphic to a member of the
complete family. -/
theorem exists_iso_rep (V : FDRep ℂ G) [Simple V] :
    ∃ a : D.Index, Nonempty (V ≅ D.rep a) := by
  by_contra hnone
  have hnone' (a : D.Index) : ¬ Nonempty (V ≅ D.rep a) := by
    intro ha
    exact hnone ⟨a, ha⟩
  have horth (a : D.Index) :
      (Nat.card G : ℂ)⁻¹ * ∑ x : G, V.character x * (D.rep a).character x = 0 := by
    have h := FDRep.char_orthonormal V (D.rep a)
    rw [if_neg (hnone' a)] at h
    simpa only [D.character_inv hG] using h
  have hzero :
      (Nat.card G : ℂ)⁻¹ * ∑ x : G, V.character x *
        (∑ a : D.Index, (Module.finrank ℂ (D.rep a) : ℂ) * (D.rep a).character x) = 0 := by
    calc
      _ = ∑ x : G, ∑ a : D.Index,
          (Module.finrank ℂ (D.rep a) : ℂ) *
            ((Nat.card G : ℂ)⁻¹ * (V.character x * (D.rep a).character x)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          rw [← mul_assoc, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a ha
          ring
      _ = ∑ a : D.Index, ∑ x : G,
          (Module.finrank ℂ (D.rep a) : ℂ) *
            ((Nat.card G : ℂ)⁻¹ * (V.character x * (D.rep a).character x)) := by
          rw [Finset.sum_comm]
      _ = ∑ a : D.Index, (Module.finrank ℂ (D.rep a) : ℂ) *
          ((Nat.card G : ℂ)⁻¹ * ∑ x : G, V.character x * (D.rep a).character x) := by
          apply Finset.sum_congr rfl
          intro a ha
          symm
          simp_rw [Finset.mul_sum]
      _ = 0 := by simp_rw [horth]; simp
  have hvalue :
      (Nat.card G : ℂ)⁻¹ * ∑ x : G, V.character x *
        (∑ a : D.Index, (Module.finrank ℂ (D.rep a) : ℂ) * (D.rep a).character x) =
          V.character 1 := by
    simp_rw [D.regular_complex hG]
    rw [Finset.sum_eq_single 1]
    · have hN : (Nat.card G : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.card_pos : 0 < Nat.card G).ne'
      simp only [if_true]
      field_simp
    · intro x hx hx1
      simp [hx1]
    · intro h1
      exact (h1 (Finset.mem_univ 1)).elim
  have hV : V.character 1 ≠ 0 := by
    rw [FDRep.char_one]
    exact_mod_cast (fdRep_finrank_pos_of_simple V).ne'
  exact hV (hvalue.symm.trans hzero)

/-- The representing index is unique. -/
theorem existsUnique_iso_rep (V : FDRep ℂ G) [Simple V] :
    ∃! a : D.Index, Nonempty (V ≅ D.rep a) := by
  obtain ⟨a, ha⟩ := D.exists_iso_rep hG V
  refine ⟨a, ha, ?_⟩
  intro b hb
  apply (D.iso_iff b a).mp
  exact ⟨hb.some.symm.trans ha.some⟩

end CompleteFDRepData

end LargestTypicalDegrees
