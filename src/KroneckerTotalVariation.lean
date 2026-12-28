import KroneckerAlmostSure

/-!
# Total variation of the squared-Kronecker law

The finite explicit estimate from the character-table development is packaged
here as the actual asymptotic `O(n⁻¹)` statement used in Theorem 3.
-/

namespace LargestTypicalDegrees

open scoped BigOperators Nat Classical Topology
open Finset Filter Asymptotics

namespace RealCharacterTable

variable {G : Type*} [Group G] [Fintype G]
variable (T : RealCharacterTable G)

local instance instFintypeIndexKroneckerTV : Fintype T.Index := T.fintypeIndex

@[simp] theorem kroneckerTV_nonneg : 0 ≤ T.kroneckerTV := by
  unfold kroneckerTV LargestTypicalDegrees.squaredDensityTV
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg fun x _ => mul_nonneg (T.tripleWeight_nonneg x) (abs_nonneg _)

end RealCharacterTable

section SymmetricFamily

variable (T : ∀ n, RealCharacterTable (Sym n))
local instance instFintypeIndexKroneckerTVFamily (n : ℕ) :
    Fintype (T n).Index := (T n).fintypeIndex

/-- The squared-Kronecker law is within total variation `O(n⁻¹)` of product
Plancherel measure.  This uses no coupling and no unproved representation
input beyond the supplied character tables. -/
theorem isBigO_kroneckerTV_inverse_nat :
    (fun n => (T n).kroneckerTV) =O[atTop] (fun n => (n : ℝ)⁻¹) := by
  let N := ⌈64 * Real.exp 1 ^ 2⌉₊ + 4
  apply IsBigO.of_bound (classTailConstant + Real.sqrt classTailConstant)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn4 : 4 ≤ n := by
    dsimp [N] at hn
    omega
  have hn1nat : 1 ≤ n := by omega
  have hnreal : 64 * Real.exp 1 ^ 2 ≤ (n : ℝ) := by
    have hc : 64 * Real.exp 1 ^ 2 ≤ (⌈64 * Real.exp 1 ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have hnc : (⌈64 * Real.exp 1 ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show ⌈64 * Real.exp 1 ^ 2⌉₊ ≤ n by
        dsimp [N] at hn
        omega)
    exact hc.trans hnc
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1nat
  have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hC : 0 ≤ classTailConstant := by
    unfold classTailConstant
    positivity
  have hdiv : classTailConstant / (n : ℝ) ^ 2 ≤ classTailConstant / n :=
    div_le_div_of_nonneg_left hC hnpos hnsq
  rw [Real.norm_eq_abs, abs_of_nonneg (T n).kroneckerTV_nonneg,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnpos)]
  calc
    (T n).kroneckerTV ≤ classTailConstant / (n : ℝ) ^ 2 +
        Real.sqrt classTailConstant / n :=
      (T n).kroneckerTV_le_quadratic hn4 hnreal
    _ ≤ classTailConstant / n + Real.sqrt classTailConstant / n :=
      add_le_add hdiv le_rfl
    _ = (classTailConstant + Real.sqrt classTailConstant) * (n : ℝ)⁻¹ := by ring

end SymmetricFamily

end LargestTypicalDegrees
