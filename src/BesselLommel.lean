/-
Finite beta sums and BOO's Lommel evaluations for integer-order Bessel functions.
-/
import BesselBilinear

set_option maxHeartbeats 4000000

namespace LargestTypicalDegrees

/-- The integer-order Bessel series at zero argument. -/
@[simp] theorem besselJ_zero (n : ℕ) : besselJ n 0 = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
      rw [besselJ, tsum_eq_single 0]
      · simp [besselTerm]
      · intro m hm
        simp [besselTerm, zero_pow (show 2 * m ≠ 0 by omega)]
  | succ n =>
      have hterm (m : ℕ) : besselTerm (n + 1) 0 m = 0 := by
        simp [besselTerm, zero_pow (show 2 * m + (n + 1) ≠ 0 by omega)]
      simp [besselJ, hterm]

open scoped BigOperators Topology Nat
open Finset Filter

/-- Triangular reindexing of `ℕ × ℕ` by the sum of the coordinates. -/
def lommelTriangleEquiv : (ℕ × ℕ) ≃ (Σ k : ℕ, Fin (k + 1)) where
  toFun p := ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
  invFun q := (q.2.1, q.1 - q.2.1)
  left_inv p := by
    apply Prod.ext <;> simp
  right_inv q := by
    obtain ⟨k, ⟨i, hi⟩⟩ := q
    have hk : i + (k - i) = k := by omega
    apply Sigma.ext hk
    exact (Fin.heq_ext_iff (congrArg Nat.succ hk)).2 rfl

/-- Alternating binomial sum used in the Lommel evaluations. -/
noncomputable def betaSum (b n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (b + 1), (-1 : ℝ) ^ m * (Nat.choose b m : ℝ) / (m + n)

/-- Pascal/reindexing recurrence for the beta sums. -/
theorem betaSum_succ (b n : ℕ) (hn : 0 < n) :
    betaSum (b + 1) n = betaSum b n - betaSum b (n + 1) := by
  have hshift : (∑ m ∈ Finset.range (b + 1),
      (-1 : ℝ) ^ (m + 1) * (Nat.choose b m + Nat.choose b (m + 1) : ℕ) /
        (m + 1 + n)) =
      betaSum b n - (1 / n) - betaSum b (n + 1) := by
    rw [show (∑ m ∈ Finset.range (b + 1),
        (-1 : ℝ) ^ (m + 1) * (Nat.choose b m + Nat.choose b (m + 1) : ℕ) /
          (m + 1 + n)) =
        (∑ m ∈ Finset.range (b + 1),
          (-1 : ℝ) ^ (m + 1) * (Nat.choose b (m + 1) : ℝ) / (m + 1 + n)) +
        ∑ m ∈ Finset.range (b + 1),
          (-1 : ℝ) ^ (m + 1) * (Nat.choose b m : ℝ) / (m + 1 + n) by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      push_cast
      ring]
    have hfirst : (∑ m ∈ Finset.range (b + 1),
        (-1 : ℝ) ^ (m + 1) * (Nat.choose b (m + 1) : ℝ) / (m + 1 + n)) =
        betaSum b n - (1 / n) := by
      have hb : betaSum b n = (1 / n) +
          ∑ m ∈ Finset.range b, (-1 : ℝ) ^ (m + 1) * (Nat.choose b (m + 1) : ℝ) /
            (m + 1 + n) := by
        unfold betaSum
        rw [Finset.sum_range_succ']
        simp only [add_comm, add_left_comm, add_assoc]
        congr 1
        · simp
        · apply Finset.sum_congr rfl
          intro x hx
          push_cast
          ring
      rw [hb]
      conv_lhs => rw [Finset.sum_range_succ]
      simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self b), Nat.cast_zero,
        zero_div, add_zero]
      ring
    have hsecond : (∑ m ∈ Finset.range (b + 1),
        (-1 : ℝ) ^ (m + 1) * (Nat.choose b m : ℝ) / (m + 1 + n)) =
        -betaSum b (n + 1) := by
      rw [betaSum]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      push_cast
      ring
    rw [hfirst, hsecond]
    ring
  rw [betaSum, Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, pow_zero, Nat.choose_zero_right,
    Nat.cast_one, Nat.cast_zero, zero_add, one_div]
  have heq : (∑ x ∈ Finset.range (b + 1),
      (-1 : ℝ) ^ (x + 1) * ((Nat.choose b x : ℝ) + (Nat.choose b (x + 1) : ℝ)) /
        (x + 1 + n)) =
      ∑ m ∈ Finset.range (b + 1),
        (-1 : ℝ) ^ (m + 1) * (Nat.choose b m + Nat.choose b (m + 1) : ℕ) /
          (m + 1 + n) := by
    apply Finset.sum_congr rfl
    intro x hx
    push_cast
    ring
  rw [heq, hshift]
  ring

/-- The finite beta identity. -/
theorem betaSum_eval (b n : ℕ) (hn : 0 < n) :
    betaSum b n = (Nat.factorial (n - 1) * Nat.factorial b : ℝ) /
      Nat.factorial (b + n) := by
  induction b generalizing n with
  | zero =>
      have hfact : (Nat.factorial (n - 1) : ℝ) * (n : ℝ) = Nat.factorial n := by
        have hn1 : n - 1 + 1 = n := by omega
        have hNat : (n - 1).factorial * n = n.factorial := by
          conv_rhs => rw [← hn1, Nat.factorial_succ]
          rw [Nat.mul_comm, hn1]
        exact_mod_cast hNat
      simp only [betaSum, Finset.sum_range_one, Nat.choose_zero_right,
        Nat.cast_one, pow_zero, one_div, Nat.factorial_zero, Nat.cast_ofNat, zero_add]
      rw [← hfact]
      field_simp
      simp
  | succ b ih =>
      have hfact : (Nat.factorial (n - 1) : ℝ) * (n : ℝ) = Nat.factorial n := by
        have hn1 : n - 1 + 1 = n := by omega
        have hNat : (n - 1).factorial * n = n.factorial := by
          conv_rhs => rw [← hn1, Nat.factorial_succ]
          rw [Nat.mul_comm, hn1]
        exact_mod_cast hNat
      rw [betaSum_succ b n hn, ih n hn, ih (n + 1) (Nat.succ_pos n)]
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc]
      field_simp
      rw [show b + (n + 1) = (b + n) + 1 by omega, Nat.factorial_succ]
      rw [← hfact]
      push_cast
      ring


/-- The exponential weight in the first Lommel sum. -/
noncomputable def lommelWeight (n : ℕ) (z : ℝ) (m : ℕ) : ℝ :=
  z ^ m / ((Nat.factorial m : ℝ) * (m + n))

lemma summable_norm_lommelWeight (n : ℕ) (hn : 0 < n) (z : ℝ) :
    Summable (fun m : ℕ => ‖lommelWeight n z m‖) := by
  apply Summable.of_norm_bounded (g := fun m : ℕ => ‖z ^ m / (Nat.factorial m : ℝ)‖)
    (summable_norm_expTerm z)
  intro m
  have hden : (Nat.factorial m : ℝ) ≤ (Nat.factorial m : ℝ) * (m + n) := by
    have hnNat : 1 ≤ m + n := by omega
    have hn' : (1 : ℝ) ≤ (m + n : ℝ) := by exact_mod_cast hnNat
    have hfacpos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
    nlinarith
  calc
    ‖‖lommelWeight n z m‖‖ = |z| ^ m / ((Nat.factorial m : ℝ) * (m + n)) := by
      simp [lommelWeight, norm_div, norm_mul, norm_pow,
        abs_of_nonneg (show (0 : ℝ) ≤ (Nat.factorial m : ℝ) * (m + n) by positivity)]
      rw [abs_of_nonneg (show (0 : ℝ) ≤ (m + n : ℝ) by positivity)]
    _ ≤ |z| ^ m / (Nat.factorial m : ℝ) :=
      div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg z) m) (by positivity) hden
    _ = ‖z ^ m / (Nat.factorial m : ℝ)‖ := by simp [norm_div, norm_pow]

lemma summable_lommelWeight (n : ℕ) (hn : 0 < n) (z : ℝ) :
    Summable (lommelWeight n z) :=
  Summable.of_norm (summable_norm_lommelWeight n hn z)

lemma norm_lommelWeight_le (n : ℕ) (hn : 0 < n) (z : ℝ) (m : ℕ) :
    ‖lommelWeight n z m‖ ≤ |z| ^ m / (Nat.factorial m : ℝ) := by
  have hden : (Nat.factorial m : ℝ) ≤ (Nat.factorial m : ℝ) * (m + n) := by
    have hnNat : 1 ≤ m + n := by omega
    have hn' : (1 : ℝ) ≤ (m + n : ℝ) := by exact_mod_cast hnNat
    have hfacpos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
    nlinarith
  calc
    ‖lommelWeight n z m‖ = |z| ^ m / ((Nat.factorial m : ℝ) * (m + n)) := by
      simp [lommelWeight, norm_div, norm_mul, norm_pow,
        abs_of_nonneg (show (0 : ℝ) ≤ (Nat.factorial m : ℝ) * (m + n) by positivity)]
      rw [abs_of_nonneg (show (0 : ℝ) ≤ (m + n : ℝ) by positivity)]
    _ ≤ |z| ^ m / (Nat.factorial m : ℝ) :=
      div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg z) m) (by positivity) hden

/-- Absolute summability of the full Lommel array, via an independent majorant. -/
lemma summable_lommelArray (n : ℕ) (hn : 0 < n) (z : ℝ) (shift : ℕ) :
    Summable (fun p : ℕ × ℕ => lommelWeight n z p.1 * besselTerm (p.1 + shift) (2 * z) p.2) := by
  let C : ℕ → ℝ := fun m => (|z| ^ m / (Nat.factorial m : ℝ)) *
    (|z| ^ (m + shift) / (Nat.factorial (m + shift) : ℝ))
  let D : ℕ → ℝ := fun a => (|z| ^ 2) ^ a / (Nat.factorial a : ℝ)
  have hC₁ : Summable (fun m : ℕ => |z| ^ m / (Nat.factorial m : ℝ)) := by
    simpa using Real.summable_pow_div_factorial |z|
  have hC₂ : Summable (fun m : ℕ => |z| ^ (m + shift) / (Nat.factorial (m + shift) : ℝ)) :=
    (summable_nat_add_iff shift).2 (Real.summable_pow_div_factorial |z|)
  have hC₁nonneg : ∀ m : ℕ, 0 ≤ |z| ^ m / (Nat.factorial m : ℝ) := by
    intro m
    positivity
  have hC₂nonneg : ∀ m : ℕ,
      0 ≤ |z| ^ (m + shift) / (Nat.factorial (m + shift) : ℝ) := by
    intro m
    positivity
  have hC₁norm : Summable (fun m : ℕ => ‖|z| ^ m / (Nat.factorial m : ℝ)‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hC₁nonneg _)] using hC₁
  have hC₂norm : Summable (fun m : ℕ =>
      ‖|z| ^ (m + shift) / (Nat.factorial (m + shift) : ℝ)‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hC₂nonneg _)] using hC₂
  have hprod : Summable (fun p : ℕ × ℕ =>
      (|z| ^ p.1 / (Nat.factorial p.1 : ℝ)) *
        (|z| ^ (p.2 + shift) / (Nat.factorial (p.2 + shift) : ℝ))) :=
    summable_mul_of_summable_norm hC₁norm hC₂norm
  have hdiag : Function.Injective (fun m : ℕ => (m, m)) := by
    intro a b hab
    exact congrArg Prod.fst hab
  have hC : Summable C := by
    simpa only [C, Function.comp_def] using hprod.comp_injective hdiag
  have hD : Summable D := Real.summable_pow_div_factorial (|z| ^ 2)
  have hCnorm : Summable (fun m => ‖C m‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ C _ by positivity)] using hC
  have hDnonneg : ∀ a, 0 ≤ D a := by
    intro a
    dsimp [D]
    positivity
  have hDnorm : Summable (fun a => ‖D a‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hDnonneg _)] using hD
  apply Summable.of_norm_bounded (g := fun p : ℕ × ℕ => C p.1 * D p.2)
    (summable_mul_of_summable_norm hCnorm hDnorm)
  rintro ⟨m, a⟩
  have hw := norm_lommelWeight_le n hn z m
  have hb := norm_besselTerm_le (m + shift) (2 * z) a
  have hnorm : ‖2 * z‖ / 2 = |z| := by
    rw [norm_mul]
    norm_num
  rw [hnorm] at hb
  calc
    ‖lommelWeight n z m * besselTerm (m + shift) (2 * z) a‖ =
        ‖lommelWeight n z m‖ * ‖besselTerm (m + shift) (2 * z) a‖ := norm_mul _ _
    _ ≤ (|z| ^ m / (Nat.factorial m : ℝ)) *
        ((|z| ^ (m + shift) / (Nat.factorial (m + shift) : ℝ)) *
          ((|z| ^ 2) ^ a / (Nat.factorial a : ℝ))) :=
      mul_le_mul hw hb (norm_nonneg _) (by positivity)
    _ = C m * D a := by
      dsimp [C, D]
      ring

/-- Term in the first Lommel double series. -/
noncomputable def lommelFirstTerm (n : ℕ) (z : ℝ) (m a : ℕ) : ℝ :=
  lommelWeight n z m * besselTerm m (2 * z) a

/-- Target term in the first Lommel evaluation. -/
noncomputable def lommelFirstTarget (n : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  (Nat.factorial (n - 1) : ℝ) * besselTerm n (2 * z) k / z ^ n

/-- Triangular fiber of the first Lommel double series. -/
theorem lommelFirst_fiber (n : ℕ) (hn : 0 < n) (z : ℝ) (hz : z ≠ 0) (k : ℕ) :
    (∑ i : Fin (k + 1), lommelFirstTerm n z i (k - i)) = lommelFirstTarget n z k := by
  rw [Finset.sum_fin_eq_sum_range]
  have hsum : (∑ i ∈ Finset.range (k + 1),
      if h : i < k + 1 then lommelFirstTerm n z i (k - i) else 0) =
      ∑ i ∈ Finset.range (k + 1), lommelFirstTerm n z i (k - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [dif_pos (Finset.mem_range.mp hi)]
  rw [hsum]
  calc
    (∑ i ∈ Finset.range (k + 1), lommelFirstTerm n z i (k - i)) =
        (-1 : ℝ) ^ k * z ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2) * betaSum k n := by
      rw [betaSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [lommelFirstTerm, lommelWeight, besselTerm]
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hsign : (-1 : ℝ) ^ (k - i) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ i := by
        have hki : k = (k - i) + i := by omega
        conv_rhs => rw [hki, pow_add]
        rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]
        simp
      rw [hsign]
      have hsum : k - i + i = k := by omega
      rw [hsum]
      have hpow : 2 * (k - i) + i = 2 * k - i := by omega
      rw [hpow]
      rw [Nat.choose_eq_factorial_div_factorial hik]
      push_cast
      rw [Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hik), ← pow_add]
      field_simp
      have hzz : z ^ i * z ^ (k * 2 - i) = z ^ (k * 2) := by
        rw [← pow_add]
        congr 1
        omega
      ring_nf
      rw [hzz]
      push_cast
      ring
      all_goals positivity
    _ = lommelFirstTarget n z k := by
      rw [betaSum_eval k n hn, lommelFirstTarget, besselTerm]
      field_simp [hz]
      push_cast
      ring

/-- **First Lommel evaluation.** -/
theorem tsum_lommelFirst (n : ℕ) (hn : 0 < n) (z : ℝ) (hz : z ≠ 0) :
    (∑' m : ℕ, lommelWeight n z m * besselJ m (2 * z)) =
      (Nat.factorial (n - 1) : ℝ) * besselJ n (2 * z) / z ^ n := by
  let F : ℕ × ℕ → ℝ := fun p => lommelFirstTerm n z p.1 p.2
  let S := ∑' p : ℕ × ℕ, F p
  have hF : HasSum F S := (summable_lommelArray n hn z 0).hasSum
  have hL : HasSum (fun m : ℕ => lommelWeight n z m * besselJ m (2 * z)) S :=
    hF.prod_fiberwise (fun m => (summable_besselTerm m (2 * z)).hasSum.mul_left
      (lommelWeight n z m))
  let G := F ∘ lommelTriangleEquiv.symm
  have hG : HasSum G S :=
    lommelTriangleEquiv.hasSum_iff.mp (by simpa only [G, Function.comp_def,
      Equiv.symm_apply_apply] using hF)
  have hT := hG.sigma (fun k => hasSum_fintype _)
  have hTarget : HasSum (lommelFirstTarget n z) S := by
    convert hT using 1
    funext k
    simp only [G, Function.comp_apply, lommelTriangleEquiv]
    exact (lommelFirst_fiber n hn z hz k).symm
  have hEval : (∑' k : ℕ, lommelFirstTarget n z k) =
      (Nat.factorial (n - 1) : ℝ) * besselJ n (2 * z) / z ^ n := by
    unfold lommelFirstTarget
    rw [tsum_div_const, tsum_mul_left, besselJ]
  exact hL.tsum_eq.trans (hTarget.tsum_eq.symm.trans hEval)

/-- Term in the second Lommel double series. -/
noncomputable def lommelSecondTerm (n : ℕ) (z : ℝ) (m a : ℕ) : ℝ :=
  lommelWeight n z m * besselTerm (m + 1) (2 * z) a

/-- Target term in the second Lommel evaluation. -/
noncomputable def lommelSecondTarget (n : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  -(Nat.factorial (n - 1) : ℝ) * besselTerm (n - 1) (2 * z) (k + 1) / z ^ n

/-- Triangular fiber of the second Lommel double series. -/
theorem lommelSecond_fiber (n : ℕ) (hn : 0 < n) (z : ℝ) (hz : z ≠ 0) (k : ℕ) :
    (∑ i : Fin (k + 1), lommelSecondTerm n z i (k - i)) = lommelSecondTarget n z k := by
  rw [Finset.sum_fin_eq_sum_range]
  have hsum : (∑ i ∈ Finset.range (k + 1),
      if h : i < k + 1 then lommelSecondTerm n z i (k - i) else 0) =
      ∑ i ∈ Finset.range (k + 1), lommelSecondTerm n z i (k - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [dif_pos (Finset.mem_range.mp hi)]
  rw [hsum]
  calc
    (∑ i ∈ Finset.range (k + 1), lommelSecondTerm n z i (k - i)) =
        (-1 : ℝ) ^ k * z ^ (2 * k + 1) /
          ((Nat.factorial k : ℝ) * Nat.factorial (k + 1)) * betaSum k n := by
      rw [betaSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [lommelSecondTerm, lommelWeight, besselTerm]
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hsign : (-1 : ℝ) ^ (k - i) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ i := by
        have hki : k = (k - i) + i := by omega
        conv_rhs => rw [hki, pow_add]
        rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]
        simp
      rw [hsign]
      have hsum : k - i + (i + 1) = k + 1 := by omega
      rw [hsum]
      have hpow : 2 * (k - i) + (i + 1) = 2 * k + 1 - i := by omega
      rw [hpow]
      rw [Nat.choose_eq_factorial_div_factorial hik]
      push_cast
      rw [Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hik), ← pow_add]
      field_simp
      have hzz : z ^ i * z ^ (1 + k * 2 - i) = z ^ (1 + k * 2) := by
        rw [← pow_add]
        congr 1
        omega
      ring_nf
      rw [hzz]
      push_cast
      ring
      all_goals positivity
    _ = lommelSecondTarget n z k := by
      rw [betaSum_eval k n hn, lommelSecondTarget, besselTerm]
      have hzpow : z ^ (n - 1) * z = z ^ n := by
        rw [← pow_succ]
        congr 1
        omega
      have hzpow2 : z ^ 2 * z ^ (n - 1) = z * z ^ n := by
        calc
          z ^ 2 * z ^ (n - 1) = z * (z ^ (n - 1) * z) := by ring
          _ = z * z ^ n := by rw [hzpow]
      field_simp [hz]
      ring_nf
      have hn1 : 1 + k + (n - 1) = k + n := by omega
      rw [hn1]
      simp only [Nat.one_add]
      push_cast
      simp only [Nat.succ_eq_add_one]
      norm_cast
      norm_num [Int.negSucc_eq]
      linear_combination (z ^ (k * 2) * (Nat.factorial (k + 1) : ℝ) *
        (Nat.factorial (k + n) : ℝ) * (-1 : ℝ)) * hzpow2


/-- Summability of a Lommel series with an arbitrary fixed order shift. -/
lemma summable_lommelWeight_mul_besselJ (n : ℕ) (hn : 0 < n) (z : ℝ) (shift : ℕ) :
    Summable (fun m : ℕ => lommelWeight n z m * besselJ (m + shift) (2 * z)) := by
  have h := (summable_lommelArray n hn z shift).prod
  apply h.congr
  intro m
  simp only [besselJ, tsum_mul_left]

/-- **Second Lommel evaluation.**  The triangular fibers sum the Bessel
series from its second term onward; the omitted zero term is exactly `1 / z`. -/
theorem tsum_lommelSecond (n : ℕ) (hn : 0 < n) (z : ℝ) (hz : z ≠ 0) :
    (∑' m : ℕ, lommelWeight n z m * besselJ (m + 1) (2 * z)) =
      1 / z - (Nat.factorial (n - 1) : ℝ) * besselJ (n - 1) (2 * z) / z ^ n := by
  let F : ℕ × ℕ → ℝ := fun p => lommelSecondTerm n z p.1 p.2
  let S := ∑' p : ℕ × ℕ, F p
  have hF : HasSum F S := (summable_lommelArray n hn z 1).hasSum
  have hL : HasSum (fun m : ℕ => lommelWeight n z m * besselJ (m + 1) (2 * z)) S :=
    hF.prod_fiberwise (fun m => (summable_besselTerm (m + 1) (2 * z)).hasSum.mul_left
      (lommelWeight n z m))
  let G := F ∘ lommelTriangleEquiv.symm
  have hG : HasSum G S :=
    lommelTriangleEquiv.hasSum_iff.mp (by simpa only [G, Function.comp_def,
      Equiv.symm_apply_apply] using hF)
  have hT := hG.sigma (fun k => hasSum_fintype _)
  have hTarget : HasSum (lommelSecondTarget n z) S := by
    convert hT using 1
    funext k
    simp only [G, Function.comp_apply, lommelTriangleEquiv]
    exact (lommelSecond_fiber n hn z hz k).symm
  have hshift : (∑' k : ℕ, besselTerm (n - 1) (2 * z) (k + 1)) =
      besselJ (n - 1) (2 * z) - besselTerm (n - 1) (2 * z) 0 := by
    have hs := (summable_besselTerm (n - 1) (2 * z)).tsum_eq_zero_add
    rw [besselJ, hs]
    ring
  have hEval : (∑' k : ℕ, lommelSecondTarget n z k) =
      1 / z - (Nat.factorial (n - 1) : ℝ) * besselJ (n - 1) (2 * z) / z ^ n := by
    unfold lommelSecondTarget
    rw [tsum_div_const, tsum_mul_left, hshift]
    have hzero : besselTerm (n - 1) (2 * z) 0 =
        z ^ (n - 1) / (Nat.factorial (n - 1) : ℝ) := by
      simp [besselTerm]
    rw [hzero]
    have hfact : (Nat.factorial (n - 1) : ℝ) ≠ 0 := by positivity
    have hzpow : z * z ^ (n - 1) = z ^ n := by
      calc
        z * z ^ (n - 1) = z ^ (n - 1) * z := mul_comm _ _
        _ = z ^ ((n - 1) + 1) := (pow_succ _ _).symm
        _ = z ^ n := by congr 1; omega
    field_simp [hz, hfact]
    linear_combination hzpow
  exact hL.tsum_eq.trans (hTarget.tsum_eq.symm.trans hEval)


/-- Absolute summability of a Lommel series, using the uniform-in-order
Bessel bound. -/
lemma summable_norm_lommelWeight_mul_besselJ
    (n : ℕ) (hn : 0 < n) (z : ℝ) (shift : ℕ) :
    Summable (fun m : ℕ => ‖lommelWeight n z m * besselJ (m + shift) (2 * z)‖) := by
  let C : ℝ := Real.exp (‖2 * z‖ / 2) * Real.exp ((‖2 * z‖ / 2) ^ 2)
  have hC : 0 ≤ C := by positivity
  apply Summable.of_norm_bounded ((summable_norm_lommelWeight n hn z).mul_right C)
  intro m
  simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, abs_abs]
  calc
    ‖lommelWeight n z m‖ * ‖besselJ (m + shift) (2 * z)‖ ≤
        ‖lommelWeight n z m‖ * C := by
      gcongr
      exact norm_besselJZ_le_exp ((m + shift : ℕ) : ℤ) (2 * z)
    _ = ‖lommelWeight n z m‖ * C := rfl

/-- `HasSum` form of the first Lommel evaluation. -/
theorem hasSum_lommelFirst (n : ℕ) (hn : 0 < n) (z : ℝ) (hz : z ≠ 0) :
    HasSum (fun m : ℕ => lommelWeight n z m * besselJ m (2 * z))
      ((Nat.factorial (n - 1) : ℝ) * besselJ n (2 * z) / z ^ n) := by
  have h := (summable_lommelWeight_mul_besselJ n hn z 0).hasSum
  simpa only [Nat.add_zero, tsum_lommelFirst n hn z hz] using h

/-- `HasSum` form of the second Lommel evaluation. -/
theorem hasSum_lommelSecond (n : ℕ) (hn : 0 < n) (z : ℝ) (hz : z ≠ 0) :
    HasSum (fun m : ℕ => lommelWeight n z m * besselJ (m + 1) (2 * z))
      (1 / z - (Nat.factorial (n - 1) : ℝ) * besselJ (n - 1) (2 * z) / z ^ n) := by
  have h := (summable_lommelWeight_mul_besselJ n hn z 1).hasSum
  rwa [tsum_lommelSecond n hn z hz] at h

end LargestTypicalDegrees
