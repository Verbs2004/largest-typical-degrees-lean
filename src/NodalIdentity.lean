import Mathlib

/-!
# A finite nodal identity behind the hook-length formula

If `v` indexes distinct points, this file evaluates the sum of the products
obtained by shifting one node by one.  The proof uses Lagrange interpolation;
no probabilistic hook walk is needed.
-/

namespace LargestTypicalDegrees

open scoped BigOperators
open Finset Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F]

/-- Translation by `-1`, written as a Taylor polynomial. -/
private def shiftBack (p : F[X]) : F[X] := p.taylor (-1)

@[simp] private theorem eval_shiftBack (p : F[X]) (x : F) :
    (shiftBack p).eval x = p.eval (x - 1) := by
  simp [shiftBack, Polynomial.taylor_eval, sub_eq_add_neg]

@[simp] private theorem shiftBack_apply (p : F[X]) :
    shiftBack p = p.comp (X - C (1 : F)) := by
  simp [shiftBack, Polynomial.taylor_apply, sub_eq_add_neg]

/-- The coefficient of a polynomial and of its translate agree at its top degree. -/
private theorem coeff_shiftBack_sub_self (p : F[X]) :
    (shiftBack p - p).coeff p.natDegree = 0 := by
  rw [coeff_sub, shiftBack, Polynomial.coeff_taylor_natDegree, coeff_natDegree,
    leadingCoeff, sub_self]

/-- Translation by `-1` changes the next-to-leading coefficient by `-n` times
the leading coefficient. -/
private theorem coeff_shiftBack_sub_self_pred (p : F[X]) (hn : 0 < p.natDegree) :
    (shiftBack p - p).coeff (p.natDegree - 1) =
      -(p.natDegree : F) * p.leadingCoeff := by
  let n := p.natDegree
  let q := hasseDeriv (n - 1) p
  have hn1 : n - 1 + 1 = n := by omega
  have hqdeg : q.natDegree ≤ 1 := by
    have h := Polynomial.natDegree_hasseDeriv_le p (n - 1)
    dsimp [q]
    omega
  have hq0 : q.coeff 0 = p.coeff (n - 1) := by
    simp [q, Polynomial.hasseDeriv_coeff]
  have hq1 : q.coeff 1 = (n : F) * p.leadingCoeff := by
    change (hasseDeriv (n - 1) p).coeff 1 = _
    rw [Polynomial.hasseDeriv_coeff]
    rw [show 1 + (n - 1) = n by omega,
      Nat.choose_symm (show 1 ≤ n by omega), Nat.choose_one_right]
    rfl
  have hq := Polynomial.eq_X_add_C_of_natDegree_le_one hqdeg
  rw [coeff_sub, shiftBack, Polynomial.taylor_coeff]
  change (hasseDeriv (n - 1) p).eval (-1) - p.coeff (n - 1) = _
  rw [← show q = hasseDeriv (n - 1) p from rfl, hq]
  simp only [eval_add, eval_mul, eval_C, eval_X, hq0, hq1]
  change (n : F) * p.leadingCoeff * -1 + p.coeff (n - 1) - p.coeff (n - 1) =
    -(n : F) * p.leadingCoeff
  ring

/-- The two top terms of the nodal polynomial suffice to compute the coefficient
needed in the shifted-node sum. -/
private theorem nodal_aux_coeff {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → F) (hs : 0 < s.card) :
    let k := s.card
    let S := ∑ i ∈ s, v i
    let p := Lagrange.nodal s v
    (X * (shiftBack p - p) + C (k : F) * p).coeff (k - 1) =
      (k.choose 2 : F) - S := by
  intro k S p
  have hpdeg : p.natDegree = k := Lagrange.natDegree_nodal
  have hplead : p.leadingCoeff = 1 := Lagrange.nodal_monic
  have hpcoeff : p.coeff (k - 1) = -S := by
    simpa [p, k, S, Lagrange.nodal] using
      Polynomial.prod_X_sub_C_coeff_card_pred s v hs
  by_cases hk1 : k = 1
  · have hpc1 : p.coeff 1 = 1 := by
      rw [← hk1, ← hpdeg, ← leadingCoeff, hplead]
    have hpc0 : p.coeff 0 = -S := by
      simpa [hk1] using hpcoeff
    have hpform := Polynomial.eq_X_add_C_of_natDegree_le_one
      (show p.natDegree ≤ 1 by omega)
    rw [hpc1, hpc0] at hpform
    have hpform' : p = X - C S := by
      rw [hpform]
      simp [sub_eq_add_neg]
    have hP : X * (shiftBack p - p) + C (1 : F) * p = -C S := by
      rw [hpform']
      simp [shiftBack_apply, sub_comp, C_comp]
      ring
    rw [hk1]
    norm_num only [Nat.cast_one, Nat.reduceSub, Nat.choose]
    rw [hP]
    simp
  have hk2 : 2 ≤ k := by omega
  let R : F[X] := p - (X ^ k - C S * X ^ (k - 1))
  have hp : p = X ^ k - C S * X ^ (k - 1) + R := by
    dsimp [R]
    ring
  have hRdeg : R.degree < ((k - 1 : ℕ) : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    have hmk : k - 1 ≤ m := by exact_mod_cast hm
    by_cases hkm : k ≤ m
    · have hm1 : k - 1 < m := by omega
      have hm2 : k < m ∨ k = m := by omega
      rcases hm2 with hlt | rfl
      · have hpt : p.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        have hpowt : (X ^ k : F[X]).coeff m = 0 := by simp [coeff_X_pow, ne_of_gt hlt]
        have hsecond : (C S * X ^ (k - 1) : F[X]).coeff m = 0 := by
          rw [coeff_C_mul, coeff_X_pow]
          simp [ne_of_gt hm1]
        simp [R, hpt, hpowt, hsecond]
      · have hpt : p.coeff k = 1 := by
          rw [← hpdeg, ← leadingCoeff, hplead]
        have h1 : (X ^ k : F[X]).coeff k = 1 := by simp
        have h2 : (C S * X ^ (k - 1) : F[X]).coeff k = 0 := by
          rw [coeff_C_mul, coeff_X_pow, if_neg (by omega)]
          simp
        simp only [R, coeff_sub, coeff_add, hpt, h1, h2]
        ring
    · have hmeq : m = k - 1 := by omega
      subst m
      have h1 : (X ^ k : F[X]).coeff (k - 1) = 0 := by
        rw [coeff_X_pow, if_neg (by omega)]
      have h2 : (C S * X ^ (k - 1) : F[X]).coeff (k - 1) = S := by
        rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
      simp only [R, coeff_sub, coeff_add, hpcoeff, h1, h2]
      ring
  have hRtop (m : ℕ) (hm : R.natDegree ≤ m) :
      (shiftBack R - R).coeff m = 0 := by
    by_cases h : R.natDegree = m
    · rw [← h]
      exact coeff_shiftBack_sub_self R
    · have hlt : R.natDegree < m := lt_of_le_of_ne hm h
      have ht : (shiftBack R).natDegree = R.natDegree := by
        exact Polynomial.natDegree_taylor R (-1)
      rw [coeff_sub, coeff_eq_zero_of_natDegree_lt hlt, sub_zero]
      exact coeff_eq_zero_of_natDegree_lt (ht.trans_lt hlt)
  have hRnat : R.natDegree ≤ k - 2 := by
    by_cases hR0 : R = 0
    · simp [hR0, hk2]
    · have hd := (Polynomial.natDegree_lt_iff_degree_lt hR0).2 hRdeg
      omega
  have hRtop' (m : ℕ) (hm : k - 2 ≤ m) :
      (shiftBack R - R).coeff m = 0 := by
    exact hRtop m (hRnat.trans hm)
  have hpow1 : ((X ^ k).comp (X - C (1 : F))).coeff (k - 1) = -(k : F) := by
    rw [X_pow_comp]
    have he : X - C (1 : F) = X + C (-1 : F) := by simp [sub_eq_add_neg]
    rw [he, coeff_X_add_C_pow]
    rw [show k - (k - 1) = 1 by omega,
      Nat.choose_symm (show 1 ≤ k by omega), Nat.choose_one_right]
    simp
  have hpow2 : ((X ^ k).comp (X - C (1 : F))).coeff (k - 2) = (k.choose 2 : F) := by
    rw [X_pow_comp]
    have he : X - C (1 : F) = X + C (-1 : F) := by simp [sub_eq_add_neg]
    rw [he, coeff_X_add_C_pow]
    have hk : k - (k - 2) = min 2 k := by omega
    rw [hk]
    rw [min_eq_left hk2, Nat.choose_symm hk2]
    simp
  have hshift : shiftBack p =
      (X ^ k).comp (X - C (1 : F)) - C S * (X ^ (k - 1)).comp (X - C (1 : F)) + shiftBack R := by
    rw [hp]
    simp [shiftBack_apply, sub_comp, add_comp, mul_comp, C_comp]
  have hdiff1 : (shiftBack p - p).coeff (k - 1) = -(k : F) := by
    have h := coeff_shiftBack_sub_self_pred p (show 0 < p.natDegree by omega)
    simpa [hpdeg, hplead] using h
  have hdiff2 : (shiftBack p - p).coeff (k - 2) =
      (k.choose 2 : F) + (k - 1 : F) * S := by
    have hmid : ((X ^ (k - 1)).comp (X - C (1 : F)) - X ^ (k - 1)).coeff (k - 2) =
        -((k - 1 : ℕ) : F) := by
      rw [X_pow_comp]
      have he : X - C (1 : F) = X + C (-1 : F) := by simp [sub_eq_add_neg]
      rw [he, coeff_sub, coeff_X_add_C_pow, coeff_X_pow]
      rw [if_neg (by omega : ¬ k - 2 = k - 1)]
      rw [show k - 1 - (k - 2) = 1 by omega,
        show k - 2 = (k - 1) - 1 by omega,
        Nat.choose_symm (show 1 ≤ k - 1 by omega), Nat.choose_one_right]
      simp
    have hr : (shiftBack R - R).coeff (k - 2) = 0 := hRtop' _ le_rfl
    have hpoly : shiftBack p - p =
        ((X ^ k).comp (X - C (1 : F)) - X ^ k) -
          C S * ((X ^ (k - 1)).comp (X - C (1 : F)) - X ^ (k - 1)) +
          (shiftBack R - R) := by
      rw [hshift, hp]
      ring
    rw [hpoly]
    simp only [coeff_add, coeff_sub, coeff_C_mul, hpow2, hmid, hr]
    have hzero : (X ^ k : F[X]).coeff (k - 2) = 0 := by
      rw [coeff_X_pow, if_neg (by omega)]
    rw [hzero]
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    ring
  rw [coeff_add, coeff_C_mul, hpcoeff]
  rw [show k - 1 = (k - 2) + 1 by omega, coeff_X_mul, hdiff2]
  ring

/-- The auxiliary polynomial has degree smaller than the number of nodes. -/
private theorem nodal_aux_degree {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → F) (hs : 0 < s.card) :
    let k := s.card
    let p := Lagrange.nodal s v
    (X * (shiftBack p - p) + C (k : F) * p).degree < (k : WithBot ℕ) := by
  intro k p
  have hk1 : 1 ≤ k := hs
  have hpdeg : p.natDegree = k := Lagrange.natDegree_nodal
  have hplead : p.leadingCoeff = 1 := Lagrange.nodal_monic
  have hp0 : p ≠ 0 := Lagrange.nodal_ne_zero
  have hpck : p.coeff k = 1 := by
    rw [← hpdeg, ← leadingCoeff, hplead]
  have hshiftdeg : (shiftBack p).degree = p.degree := by
    exact Polynomial.degree_taylor p (-1)
  have hD : (shiftBack p - p).degree < (k : WithBot ℕ) := by
    have hsp0 : shiftBack p ≠ 0 := by simp [shiftBack, hp0]
    have h := Polynomial.degree_sub_lt_left hshiftdeg hsp0 (by
      rw [shiftBack, Polynomial.leadingCoeff_taylor, hplead])
    rwa [hshiftdeg, Lagrange.degree_nodal] at h
  have hXD : (X * (shiftBack p - p)).degree ≤ (k : WithBot ℕ) := by
    calc
      _ ≤ 1 + (shiftBack p - p).degree := by
        simpa [add_comm] using Polynomial.degree_mul_le X (shiftBack p - p)
      _ = (shiftBack p - p).degree + 1 := add_comm _ _
      _ ≤ (k : WithBot ℕ) := Nat.WithBot.add_one_le_of_lt hD
  have hCp : (C (k : F) * p).degree ≤ (k : WithBot ℕ) := by
    have hk0 : (k : F) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [Polynomial.degree_C_mul hk0, Lagrange.degree_nodal]
  have hnat : (X * (shiftBack p - p) + C (k : F) * p).natDegree ≤ k := by
    rw [Polynomial.natDegree_le_iff_degree_le]
    exact (Polynomial.degree_add_le _ _).trans (max_le hXD hCp)
  have htop : (X * (shiftBack p - p) + C (k : F) * p).coeff k = 0 := by
    have hx : (X * (shiftBack p - p)).coeff k = (shiftBack p - p).coeff (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [Polynomial.coeff_X_mul]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hx, hpck]
    have hs := coeff_shiftBack_sub_self_pred p (show 0 < p.natDegree by omega)
    rw [hpdeg, hplead, mul_one] at hs
    rw [hs]
    ring
  have hpred := Polynomial.natDegree_le_pred hnat htop
  have hdeg := Polynomial.natDegree_le_iff_degree_le.mp hpred
  exact hdeg.trans_lt (by exact_mod_cast (show k - 1 < k by omega))

/-- **Shifted-node sum identity.**  For distinct nodes `v`, the sum of the
products obtained by shifting one node back by one is the sum of the nodes
minus `card.choose 2`.  This is the algebraic form of the corner recurrence
for the Frobenius row formula. -/
theorem sum_shifted_node_ratio {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → F) (hvs : Set.InjOn v s) :
    (∑ i ∈ s, v i * ∏ j ∈ s.erase i, (v i - 1 - v j) / (v i - v j)) =
      (∑ i ∈ s, v i) - (s.card.choose 2 : F) := by
  classical
  by_cases hs : s.card = 0
  · have hse : s = ∅ := Finset.card_eq_zero.mp hs
    subst s
    simp
  have hspos : 0 < s.card := Nat.pos_of_ne_zero hs
  let p := Lagrange.nodal s v
  let P := X * (shiftBack p - p) + C (s.card : F) * p
  have hc := Lagrange.coeff_eq_sum hvs (nodal_aux_degree s v hspos)
  have hcoef := nodal_aux_coeff s v hspos
  change P.coeff (s.card - 1) = _ at hc
  rw [hcoef] at hc
  have hterm (i : ι) (hi : i ∈ s) :
      P.eval (v i) / ∏ j ∈ s.erase i, (v i - v j) =
        -(v i * ∏ j ∈ s.erase i, (v i - 1 - v j) / (v i - v j)) := by
    have hzero : p.eval (v i) = 0 := by
      simpa [p] using Lagrange.eval_nodal_at_node (v := v) hi
    have hPeval : P.eval (v i) = v i * p.eval (v i - 1) := by
      simp [P, hzero]
    have hEval : p.eval (v i - 1) = -∏ j ∈ s.erase i, (v i - 1 - v j) := by
      change (Lagrange.nodal s v).eval (v i - 1) = _
      rw [Lagrange.eval_nodal, ← Finset.mul_prod_erase _ _ hi]
      simp
    rw [hPeval, hEval]
    rw [Finset.prod_div_distrib]
    ring
  have hsum : (∑ i ∈ s, P.eval (v i) / ∏ j ∈ s.erase i, (v i - v j)) =
      -(∑ i ∈ s, v i * ∏ j ∈ s.erase i, (v i - 1 - v j) / (v i - v j)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hterm
  rw [hsum] at hc
  linear_combination hc

end

end LargestTypicalDegrees
