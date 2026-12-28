import NodalIdentity

/-!
# A forward shifted-node identity

When one of the distinct nodes is zero, the normalized forward shifts have
weights summing to one.  This is the algebraic identity behind adding a corner
to a Young diagram.
-/

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset Polynomial

noncomputable section

variable {F : Type*} [Field F]

private theorem forward_eval_identity {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → F) {i i₀ : ι} (hi : i ∈ s) (hi₀ : i₀ ∈ s)
    (hv₀ : v i₀ = 0) :
    (v i + 1) * ∏ j ∈ s.erase i₀, (v i + 1 - v j) =
      ∏ j ∈ s.erase i, (v i + 1 - v j) := by
  classical
  by_cases hii : i = i₀
  · subst i
    simp [hv₀]
  · let f : ι → F := fun j => v i + 1 - v j
    have hi₀' : i₀ ∈ s.erase i := Finset.mem_erase.mpr ⟨Ne.symm hii, hi₀⟩
    have hi' : i ∈ s.erase i₀ := Finset.mem_erase.mpr ⟨hii, hi⟩
    have hA := Finset.mul_prod_erase (s.erase i) f hi₀'
    have hQ := Finset.mul_prod_erase (s.erase i₀) f hi'
    have hfi : f i = 1 := by simp [f]
    have herase : (s.erase i).erase i₀ = (s.erase i₀).erase i := by
      ext j
      simp only [Finset.mem_erase]
      tauto
    change (v i + 1) * ∏ j ∈ s.erase i₀, f j = ∏ j ∈ s.erase i, f j
    rw [← hQ, hfi, one_mul, ← herase]
    calc
      (v i + 1) * ∏ x ∈ (s.erase i).erase i₀, f x =
          f i₀ * ∏ x ∈ (s.erase i).erase i₀, f x := by simp [f, hv₀]
      _ = ∏ j ∈ s.erase i, f j := hA

/-- **Normalized forward shifted-node identity.**  If `v` is injective on `s`,
one node is zero, and no node is `-1`, then the sum of its normalized forward
shift weights is one. -/
theorem sum_forward_node_ratio {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → F) (hvs : Set.InjOn v s)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hv₀ : v i₀ = 0)
    (hplus : ∀ i ∈ s, v i + 1 ≠ 0) :
    (∑ i ∈ s, (∏ j ∈ s.erase i, (v i + 1 - v j) / (v i - v j)) /
      (v i + 1)) = 1 := by
  classical
  let q : F[X] := ∏ j ∈ s.erase i₀, (X - C (v j - 1))
  have hqmonic : q.Monic := by
    apply Polynomial.monic_prod_of_monic
    intro j hj
    exact Polynomial.monic_X_sub_C _
  have hqdeg : q.natDegree = s.card - 1 := by
    change (∏ j ∈ s.erase i₀, (X - C (v j - 1))).natDegree = s.card - 1
    rw [Polynomial.natDegree_prod_of_monic]
    · simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      exact Finset.card_erase_of_mem hi₀
    · intro j hj
      exact Polynomial.monic_X_sub_C _
  have hqdegree : q.degree < (s.card : WithBot ℕ) := by
    rw [← Polynomial.natDegree_lt_iff_degree_lt hqmonic.ne_zero, hqdeg]
    have hs : 0 < s.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
    omega
  have hcoeff : q.coeff (s.card - 1) = 1 := by
    rw [← hqdeg]
    exact hqmonic.coeff_natDegree
  have hsum := Lagrange.coeff_eq_sum hvs hqdegree
  rw [hcoeff] at hsum
  refine (Finset.sum_congr rfl ?_).trans hsum.symm
  intro i hi
  have heval : q.eval (v i) = ∏ j ∈ s.erase i₀, (v i + 1 - v j) := by
    simp only [q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    apply Finset.prod_congr rfl
    intro j hj
    ring
  rw [Finset.prod_div_distrib]
  have hid := forward_eval_identity s v hi hi₀ hv₀
  have hplusi := hplus i hi
  have hmain : (∏ j ∈ s.erase i, (v i + 1 - v j)) / (v i + 1) =
      q.eval (v i) := by
    rw [heval, ← hid, mul_div_cancel_left₀ _ hplusi]
  calc
    (∏ j ∈ s.erase i, (v i + 1 - v j)) /
          (∏ j ∈ s.erase i, (v i - v j)) / (v i + 1) =
        (∏ j ∈ s.erase i, (v i + 1 - v j)) / (v i + 1) /
          (∏ j ∈ s.erase i, (v i - v j)) := by ring
    _ = q.eval (v i) / ∏ j ∈ s.erase i, (v i - v j) := by rw [hmain]

end

end LargestTypicalDegrees
