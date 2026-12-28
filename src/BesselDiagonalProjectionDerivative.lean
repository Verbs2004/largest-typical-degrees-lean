/-
Derivative of a diagonal Bessel projection entry, via its tail series.
-/
import BooDiagonalDerivative

set_option maxHeartbeats 1000000

noncomputable section

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory Finset

namespace LargestTypicalDegrees

lemma natSucc_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ n =>
      rw [pow_succ]
      have h := Nat.one_le_two_pow (n := n + 1)
      omega

/-- Factorial-order Bessel bound on a bounded interval. -/
lemma norm_besselJ_two_mul_le_factorial_exp {R y : ℝ} (hy : |y| ≤ R) (n : ℕ) :
    ‖besselJ n (2 * y)‖ ≤ Real.exp (R ^ 2) * R ^ n / (Nat.factorial n : ℝ) := by
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) hy
  have h := norm_besselJ_le_exp_div_add_one n (2 * y)
  have hnorm : ‖2 * y‖ / 2 = |y| := by rw [norm_mul]; norm_num
  rw [hnorm] at h
  have hexp : Real.exp (|y| ^ 2 / ((n : ℝ) + 1)) ≤ Real.exp (R ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hy2 : |y| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
    calc
      |y| ^ 2 / ((n : ℝ) + 1) ≤ R ^ 2 / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right hy2 (by positivity)
      _ ≤ R ^ 2 := by
        apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
        have hR2 : 0 ≤ R ^ 2 := by positivity
        nlinarith
  calc
    ‖besselJ n (2 * y)‖ ≤
        (|y| ^ n / (Nat.factorial n : ℝ)) * Real.exp (|y| ^ 2 / ((n : ℝ) + 1)) := h
    _ ≤ (R ^ n / (Nat.factorial n : ℝ)) * Real.exp (R ^ 2) := by
      have hp : |y| ^ n / (Nat.factorial n : ℝ) ≤ R ^ n / (Nat.factorial n : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy _) (by positivity)
      exact mul_le_mul hp hexp (Real.exp_nonneg _)
        (div_nonneg (pow_nonneg hR0 _) (by positivity))
    _ = Real.exp (R ^ 2) * R ^ n / (Nat.factorial n : ℝ) := by ring

lemma factorial_prev_ratio_bound {R : ℝ} (hR : 1 ≤ R) (q : ℕ) (hq : 0 < q) :
    R ^ (q - 1) / (Nat.factorial (q - 1) : ℝ) ≤
      (q : ℝ) * R ^ q / (Nat.factorial q : ℝ) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hcancel : ((p + 1 : ℕ) : ℝ) * R ^ (p + 1) /
      (Nat.factorial (p + 1) : ℝ) = R ^ (p + 1) / (Nat.factorial p : ℝ) := by
    rw [Nat.factorial_succ]
    field_simp
    norm_cast
  have hpred : p.succ - 1 = p := by omega
  rw [hpred, hcancel]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [pow_succ]
  have hp : 0 ≤ R ^ p := pow_nonneg (le_trans zero_le_one hR) p
  nlinarith

lemma factorial_next_ratio_bound {R : ℝ} (hR : 1 ≤ R) (q : ℕ) :
    R ^ (q + 1) / (Nat.factorial (q + 1) : ℝ) ≤
      R * R ^ q / (Nat.factorial q : ℝ) := by
  rw [mul_comm R (R ^ q), ← pow_succ]
  exact div_le_div_of_nonneg_left (pow_nonneg (le_trans zero_le_one hR) _)
    (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ q))

lemma factorial_poly_ratio_bound {R : ℝ} (q : ℕ) :
    ((q : ℝ) + 1) / (Nat.factorial q : ℝ) ≤ 2 ^ q := by
  have hq : q + 1 ≤ 2 ^ q := natSucc_le_two_pow q
  have hqR : (q : ℝ) + 1 ≤ 2 ^ q := by exact_mod_cast hq
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial q : ℝ))).2
  have hf : (1 : ℝ) ≤ (Nat.factorial q : ℝ) := by
    exact_mod_cast (Nat.factorial_pos q)
  have hp : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  nlinarith

/-- The simple factorial majorant used for the derivative of a Bessel tail. -/
lemma summable_bessel_tail_derivative_majorant (n : ℕ) (C A : ℝ) :
    Summable (fun a : ℕ => C * A ^ (a + (n + 1)) /
      (Nat.factorial (a + (n + 1)) : ℝ)) := by
  have h := (Real.summable_pow_div_factorial A).mul_left C
  have hs := (summable_nat_add_iff (n + 1)).2 h
  apply hs.congr
  intro a
  exact (mul_div_assoc _ _ _).symm



/-- Product-rule derivative of one diagonal Bessel-tail term. -/
theorem hasDerivAt_besselProjectionTermZ_natDiag (n a : ℕ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => besselProjectionTermZ (n : ℤ) (n : ℤ) (2 * y) a)
      (2 * besselJ (n + a + 1) (2 * t) * besselJ (n + a) (2 * t) -
        2 * besselJ (n + a + 1) (2 * t) * besselJ (n + a + 2) (2 * t)) t := by
  have hq : (n : ℤ) + ((a + 1 : ℕ) : ℤ) = ((n + a + 1 : ℕ) : ℤ) := by
    push_cast
    ring
  have h := (hasDerivAt_besselJZ_two_mul ((n : ℤ) + ((a + 1 : ℕ) : ℤ)) t).mul
    (hasDerivAt_besselJZ_two_mul ((n : ℤ) + ((a + 1 : ℕ) : ℤ)) t)
  rw [hq] at h
  have hp : ((n + a + 1 : ℕ) : ℤ) - 1 = ((n + a : ℕ) : ℤ) := by
    push_cast
    omega
  have hn : ((n + a + 1 : ℕ) : ℤ) + 1 = ((n + a + 2 : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hp, hn] at h
  simp only [besselJZ_natCast'] at h
  refine h.congr_deriv ?_
  ring

/-- The diagonal Bessel projection is differentiable, with derivative equal to
the telescoping sum of the derivatives of its tail terms. -/
theorem hasDerivAt_besselProjection_natDiag (n : ℕ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => besselProjection (n : ℤ) (n : ℤ) y)
      (2 * besselJ n (2 * t) * besselJ (n + 1) (2 * t)) t := by
  let R : ℝ := |t| + 1
  let E : ℝ := Real.exp (R ^ 2)
  let C : ℝ := 2 * E ^ 2 * R
  let A : ℝ := 2 * R ^ 2
  let u : ℕ → ℝ := fun a => C * A ^ (a + (n + 1)) /
    (Nat.factorial (a + (n + 1)) : ℝ)
  let g : ℕ → ℝ → ℝ := fun a y =>
    2 * besselJ (n + a + 1) (2 * y) * besselJ (n + a) (2 * y) -
      2 * besselJ (n + a + 1) (2 * y) * besselJ (n + a + 2) (2 * y)
  have hR : 1 ≤ R := by
    dsimp [R]
    have := abs_nonneg t
    linarith
  have hu : Summable u := summable_bessel_tail_derivative_majorant n C A
  have htR : |t| < R := by dsimp [R]; linarith
  have htmem : t ∈ Set.Ioo (-R) R := by
    exact ⟨by exact_mod_cast (neg_lt_of_abs_lt htR), by exact_mod_cast (lt_of_abs_lt htR)⟩
  have hbound : ∀ a : ℕ, ∀ y : ℝ, y ∈ Set.Ioo (-R) R → ‖g a y‖ ≤ u a := by
    intro a y hy
    have hyR : |y| ≤ R := (abs_lt.mpr hy).le
    let q := n + a + 1
    have hq : 0 < q := by dsimp [q]; omega
    have hJq := norm_besselJ_two_mul_le_factorial_exp hyR q
    have hJp := norm_besselJ_two_mul_le_factorial_exp hyR (q - 1)
    have hJn := norm_besselJ_two_mul_le_factorial_exp hyR (q + 1)
    have hprev := factorial_prev_ratio_bound hR q hq
    have hnext := factorial_next_ratio_bound hR q
    have hsum : R ^ (q - 1) / (Nat.factorial (q - 1) : ℝ) +
        R ^ (q + 1) / (Nat.factorial (q + 1) : ℝ) ≤
        ((q : ℝ) + R) * (R ^ q / (Nat.factorial q : ℝ)) := by
      calc
        R ^ (q - 1) / (Nat.factorial (q - 1) : ℝ) +
            R ^ (q + 1) / (Nat.factorial (q + 1) : ℝ) ≤
            (q : ℝ) * R ^ q / (Nat.factorial q : ℝ) +
              R * R ^ q / (Nat.factorial q : ℝ) := add_le_add hprev hnext
        _ = ((q : ℝ) + R) * (R ^ q / (Nat.factorial q : ℝ)) := by ring
    have hpoly : ((q : ℝ) + R) * (R ^ q / (Nat.factorial q : ℝ)) *
        (R ^ q / (Nat.factorial q : ℝ)) ≤ R * A ^ q / (Nat.factorial q : ℝ) := by
      have hqr : (q : ℝ) + R ≤ R * ((q : ℝ) + 1) := by
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        nlinarith
      have hp := factorial_poly_ratio_bound (R := R) q
      calc
        ((q : ℝ) + R) * (R ^ q / (Nat.factorial q : ℝ)) *
            (R ^ q / (Nat.factorial q : ℝ)) ≤
            (R * ((q : ℝ) + 1)) * (R ^ q / (Nat.factorial q : ℝ)) *
              (R ^ q / (Nat.factorial q : ℝ)) := by
          have hnonneg : 0 ≤ R ^ q / (Nat.factorial q : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hqr hnonneg) hnonneg
        _ = R * (((q : ℝ) + 1) / (Nat.factorial q : ℝ)) *
            (R ^ (q + q) / (Nat.factorial q : ℝ)) := by
          rw [pow_add]
          ring
        _ ≤ R * (2 ^ q) * (R ^ (q + q) / (Nat.factorial q : ℝ)) := by
          have hnonneg : 0 ≤ R ^ (q + q) / (Nat.factorial q : ℝ) := by positivity
          have hR0 : 0 ≤ R := le_trans zero_le_one hR
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp hR0) hnonneg
        _ = R * A ^ q / (Nat.factorial q : ℝ) := by
          have hpq : R ^ (q + q) = R ^ (2 * q) := by congr 1; omega
          have hR2 : (R ^ 2) ^ q = R ^ (2 * q) := by
            rw [← pow_mul]
          dsimp [A]
          rw [mul_pow, hpq, hR2]
          ring
    have hmain : 2 * E ^ 2 * (R ^ q / (Nat.factorial q : ℝ)) *
        (((q : ℝ) + R) * (R ^ q / (Nat.factorial q : ℝ))) ≤ C * A ^ q / (Nat.factorial q : ℝ) := by
      calc
        2 * E ^ 2 * (R ^ q / (Nat.factorial q : ℝ)) *
            (((q : ℝ) + R) * (R ^ q / (Nat.factorial q : ℝ))) =
            2 * E ^ 2 * (((q : ℝ) + R) * (R ^ q / (Nat.factorial q : ℝ)) *
              (R ^ q / (Nat.factorial q : ℝ))) := by ring
        _ ≤ 2 * E ^ 2 * (R * A ^ q / (Nat.factorial q : ℝ)) := by
          have hE : 0 ≤ 2 * E ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left hpoly hE
        _ = C * A ^ q / (Nat.factorial q : ℝ) := by dsimp [C]; ring
    change ‖g a y‖ ≤ u a
    calc
      ‖g a y‖ ≤ ‖2 * besselJ (n + a + 1) (2 * y) * besselJ (n + a) (2 * y)‖ +
          ‖2 * besselJ (n + a + 1) (2 * y) * besselJ (n + a + 2) (2 * y)‖ := by
        dsimp [g]
        simpa only [Real.norm_eq_abs] using
          (norm_sub_le
            (2 * besselJ (n + a + 1) (2 * y) * besselJ (n + a) (2 * y))
            (2 * besselJ (n + a + 1) (2 * y) * besselJ (n + a + 2) (2 * y)))
      _ = 2 * ‖besselJ (n + a + 1) (2 * y)‖ * ‖besselJ (n + a) (2 * y)‖ +
          2 * ‖besselJ (n + a + 1) (2 * y)‖ * ‖besselJ (n + a + 2) (2 * y)‖ := by
        simp only [norm_mul]
        norm_num
      _ ≤ 2 * (E * R ^ q / (Nat.factorial q : ℝ)) *
          (E * R ^ (q - 1) / (Nat.factorial (q - 1) : ℝ)) +
          2 * (E * R ^ q / (Nat.factorial q : ℝ)) *
            (E * R ^ (q + 1) / (Nat.factorial (q + 1) : ℝ)) := by
        have hq1 : n + a + 1 = q := rfl
        have hq0 : n + a = q - 1 := by dsimp [q]
        have hq2 : n + a + 2 = q + 1 := by dsimp [q]
        rw [hq2, hq1, hq0]
        gcongr
      _ = 2 * E ^ 2 * (R ^ q / (Nat.factorial q : ℝ)) *
          (R ^ (q - 1) / (Nat.factorial (q - 1) : ℝ) +
            R ^ (q + 1) / (Nat.factorial (q + 1) : ℝ)) := by ring
      _ ≤ 2 * E ^ 2 * (R ^ q / (Nat.factorial q : ℝ)) *
          (((q : ℝ) + R) * (R ^ q / (Nat.factorial q : ℝ))) := by
        have hE : 0 ≤ 2 * E ^ 2 * (R ^ q / (Nat.factorial q : ℝ)) := by positivity
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum hE
      _ ≤ C * A ^ q / (Nat.factorial q : ℝ) := hmain
      _ = u a := by dsimp [u, q]; congr 3 <;> omega
  have hsum : (∑' a, g a t) = 2 * besselJ n (2 * t) * besselJ (n + 1) (2 * t) := by
    let G : ℕ → ℝ := fun a => 2 * besselJ (n + a) (2 * t) * besselJ (n + a + 1) (2 * t)
    have hG : Tendsto G atTop (𝓝 0) := by
      have h0 := tendsto_besselJ_atTop (2 * t)
      have h1 := h0.comp (tendsto_add_atTop_nat n)
      have h2 := h0.comp (tendsto_add_atTop_nat (n + 1))
      have hmul : Tendsto
          (fun a : ℕ => besselJ (n + a) (2 * t) * besselJ (n + a + 1) (2 * t))
          atTop (𝓝 (0 * 0)) := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, Nat.add_comm,
          Nat.add_left_comm, Nat.add_assoc] using h1.mul h2
      have hconst : Tendsto
          (fun a : ℕ => (2 : ℝ) * (besselJ (n + a) (2 * t) * besselJ (n + a + 1) (2 * t)))
          atTop (𝓝 (2 * (0 * 0))) := tendsto_const_nhds.mul hmul
      simpa only [G, Function.comp_def, Nat.cast_add, Nat.cast_one, zero_mul, mul_zero,
        mul_assoc] using hconst
    have hs : Summable (fun a => g a t) :=
      Summable.of_norm_bounded hu (fun a => hbound a t htmem)
    have h1 := hs.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => ∑ a ∈ range N, g a t) atTop (𝓝 (G 0)) := by
      have hlim : Tendsto (fun N : ℕ => G 0 - G N) atTop (𝓝 (G 0 - 0)) :=
        tendsto_const_nhds.sub hG
      have hlim' : Tendsto (fun N : ℕ => G 0 - G N) atTop (𝓝 (G 0)) := by
        simpa only [sub_zero] using hlim
      have htelescope (N : ℕ) : G 0 - G N = (∑ a ∈ range N, g a t) := by
        rw [← Finset.sum_range_sub' G N]
        apply Finset.sum_congr rfl
        intro a ha
        dsimp [g, G]
        congr 1 <;> ring
      exact hlim'.congr' (Filter.Eventually.of_forall htelescope)
    change (∑' a, g a t) = G 0
    exact tendsto_nhds_unique h1 h2
  have hder := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun a y _ => hasDerivAt_besselProjectionTermZ_natDiag n a y) hbound htmem
    (summable_besselProjectionTermZ (n : ℤ) (n : ℤ) (2 * t)) htmem
  rw [hsum] at hder
  exact hder

end LargestTypicalDegrees
