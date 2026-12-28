/-
Bilateral Bessel Gram identities, proved from the power series and the
three-term recurrence.  No Fourier or determinantal statement is assumed.
-/
import BesselInt

open scoped BigOperators Topology Nat
open Finset Filter

namespace LargestTypicalDegrees

/-- The series summand for the integer-order Bessel function, including the
sign in a negative order. -/
noncomputable def besselTermZ (z : ℤ) (x : ℝ) (m : ℕ) : ℝ :=
  match z with
  | Int.ofNat n => besselTerm n x m
  | Int.negSucc n => (-1 : ℝ) ^ (n + 1) * besselTerm (n + 1) x m

lemma besselJZ_eq_tsum (z : ℤ) (x : ℝ) :
    besselJZ z x = ∑' m : ℕ, besselTermZ z x m := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
      change (-1 : ℝ) ^ (n + 1) * besselJ (n + 1) x = _
      rw [besselJ, ← tsum_mul_left]
      rfl

/-- The fiber of `(a,b) ↦ a-b` over an integer, parametrized by `ℕ`. -/
def natDiffFiberEquiv (z : ℤ) :
    ℕ ≃ {p : ℕ × ℕ // (p.1 : ℤ) - (p.2 : ℤ) = z} :=
  match z with
  | Int.ofNat k =>
      { toFun := fun n => ⟨(n + k, n), by simp⟩
        invFun := fun p => p.1.2
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨⟨a, b⟩, hp⟩
          change (a : ℤ) - (b : ℤ) = (k : ℤ) at hp
          apply Subtype.ext
          simp only
          apply Prod.ext <;> simp
          all_goals omega }
  | Int.negSucc k =>
      { toFun := fun n => ⟨(n, n + k + 1), by
          simp only [Int.negSucc_eq]
          push_cast
          omega⟩
        invFun := fun p => p.1.1
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨⟨a, b⟩, hp⟩
          simp only [Int.negSucc_eq] at hp
          apply Subtype.ext
          simp only
          apply Prod.ext <;> simp
          all_goals omega }

lemma summable_norm_expTerm (r : ℝ) :
    Summable (fun n : ℕ => ‖r ^ n / (Nat.factorial n : ℝ)‖) := by
  simpa [norm_div, norm_pow, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ Nat.factorial _)] using
    Real.summable_pow_div_factorial ‖r‖

lemma hasSum_expTerm (r : ℝ) :
    HasSum (fun n : ℕ => r ^ n / (Nat.factorial n : ℝ)) (Real.exp r) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp r

lemma natDiffFiber_term (z : ℤ) (x : ℝ) (m : ℕ) :
    (x / 2) ^ ((natDiffFiberEquiv z m).1.1) /
        (Nat.factorial (natDiffFiberEquiv z m).1.1 : ℝ) *
      ((-x / 2) ^ ((natDiffFiberEquiv z m).1.2) /
        (Nat.factorial (natDiffFiberEquiv z m).1.2 : ℝ)) =
      besselTermZ z x m := by
  cases z with
  | ofNat n =>
      change (x / 2) ^ (m + n) / (Nat.factorial (m + n) : ℝ) *
        ((-x / 2) ^ m / (Nat.factorial m : ℝ)) = besselTerm n x m
      simp only [besselTerm, Nat.cast_mul]
      rw [show -x / 2 = -(x / 2) by ring, neg_pow]
      simp only [pow_add]
      field_simp
      ring
  | negSucc n =>
      change (x / 2) ^ m / (Nat.factorial m : ℝ) *
        ((-x / 2) ^ (m + n + 1) / (Nat.factorial (m + n + 1) : ℝ)) =
          (-1 : ℝ) ^ (n + 1) * besselTerm (n + 1) x m
      simp only [besselTerm, Nat.cast_mul]
      rw [show -x / 2 = -(x / 2) by ring, neg_pow]
      simp only [pow_add]
      field_simp
      ring

/-- The bilateral Bessel generating function at parameter one.  Grouping the
Cauchy product `exp (x/2) * exp (-x/2)` by the difference of its indices gives
exactly the integer-order Bessel series. -/
theorem hasSum_besselJZ (x : ℝ) : HasSum (fun z : ℤ => besselJZ z x) 1 := by
  let F : ℕ × ℕ → ℝ := fun p =>
    (x / 2) ^ p.1 / (Nat.factorial p.1 : ℝ) *
      ((-x / 2) ^ p.2 / (Nat.factorial p.2 : ℝ))
  have hx : Summable (fun n : ℕ => ‖(x / 2) ^ n / (Nat.factorial n : ℝ)‖) :=
    summable_norm_expTerm (x / 2)
  have hnx : Summable (fun n : ℕ => ‖(-x / 2) ^ n / (Nat.factorial n : ℝ)‖) :=
    summable_norm_expTerm (-x / 2)
  have hprod : HasSum F 1 := by
    have h := (hasSum_expTerm (x / 2)).mul (hasSum_expTerm (-x / 2))
      (summable_mul_of_summable_norm hx hnx)
    have he : Real.exp (x / 2) * Real.exp (-x / 2) = 1 := by
      rw [← Real.exp_add, show x / 2 + -x / 2 = 0 by ring, Real.exp_zero]
    rw [he] at h
    exact h
  have hfiber := hprod.tsum_fiberwise (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
  have heq : (fun z : ℤ => ∑' (p : {p : ℕ × ℕ //
      (p.1 : ℤ) - (p.2 : ℤ) = z}), F p) = (fun z => besselJZ z x) := by
    funext z
    calc
      (∑' (p : {p : ℕ × ℕ // (p.1 : ℤ) - (p.2 : ℤ) = z}), F p) =
          ∑' m : ℕ, F (natDiffFiberEquiv z m) :=
        (natDiffFiberEquiv z).tsum_eq (fun p => F p.1) |>.symm
      _ = ∑' m : ℕ, besselTermZ z x m := by
        apply tsum_congr
        intro m
        exact natDiffFiber_term z x m
      _ = besselJZ z x := (besselJZ_eq_tsum z x).symm
  change HasSum (fun z : ℤ => ∑' (p : {p : ℕ × ℕ //
    (p.1 : ℤ) - (p.2 : ℤ) = z}), F p.1) 1 at hfiber
  rw [heq] at hfiber
  exact hfiber

theorem summable_besselJZ (x : ℝ) : Summable (fun z : ℤ => besselJZ z x) :=
  (hasSum_besselJZ x).summable

@[simp] theorem tsum_besselJZ (x : ℝ) : ∑' z : ℤ, besselJZ z x = 1 :=
  (hasSum_besselJZ x).tsum_eq



lemma natDiffFiber_term_zpow (z : ℤ) (x u : ℝ) (hu : u ≠ 0) (m : ℕ) :
    (x * u / 2) ^ ((natDiffFiberEquiv z m).1.1) /
        (Nat.factorial (natDiffFiberEquiv z m).1.1 : ℝ) *
      ((-x / (2 * u)) ^ ((natDiffFiberEquiv z m).1.2) /
        (Nat.factorial (natDiffFiberEquiv z m).1.2 : ℝ)) =
      besselTermZ z x m * u ^ z := by
  cases z with
  | ofNat n =>
      change (x * u / 2) ^ (m + n) / (Nat.factorial (m + n) : ℝ) *
        ((-x / (2 * u)) ^ m / (Nat.factorial m : ℝ)) =
          besselTerm n x m * u ^ (n : ℤ)
      simp only [besselTerm, Nat.cast_mul, zpow_natCast]
      rw [show -x / (2 * u) = -(x / (2 * u)) by ring]
      rw [neg_pow]
      simp only [div_pow, mul_pow, pow_add]
      field_simp
      ring
  | negSucc n =>
      change (x * u / 2) ^ m / (Nat.factorial m : ℝ) *
        ((-x / (2 * u)) ^ (m + n + 1) / (Nat.factorial (m + n + 1) : ℝ)) =
          (-1 : ℝ) ^ (n + 1) * besselTerm (n + 1) x m * u ^ (Int.negSucc n)
      simp only [besselTerm, Nat.cast_mul, Int.negSucc_eq, zpow_neg]
      rw [show -x / (2 * u) = -(x / (2 * u)) by ring]
      rw [neg_pow]
      simp only [div_pow, mul_pow, pow_add]
      have huPow : u ^ ((n : ℤ) + 1) = u ^ n * u := by
        rw [zpow_add₀ hu, zpow_one, zpow_natCast]
      field_simp
      rw [huPow]
      ring

/-- The full Laurent generating function of the integer-order Bessel series,
at any nonzero real parameter. -/
theorem hasSum_besselJZ_zpow (x u : ℝ) (hu : u ≠ 0) :
    HasSum (fun z : ℤ => besselJZ z x * u ^ z)
      (Real.exp ((x / 2) * (u - u⁻¹))) := by
  let F : ℕ × ℕ → ℝ := fun p =>
    (x * u / 2) ^ p.1 / (Nat.factorial p.1 : ℝ) *
      ((-x / (2 * u)) ^ p.2 / (Nat.factorial p.2 : ℝ))
  have hx : Summable (fun n : ℕ => ‖(x * u / 2) ^ n / (Nat.factorial n : ℝ)‖) :=
    summable_norm_expTerm (x * u / 2)
  have hnx : Summable (fun n : ℕ => ‖(-x / (2 * u)) ^ n /
      (Nat.factorial n : ℝ)‖) := summable_norm_expTerm (-x / (2 * u))
  have hprod : HasSum F (Real.exp ((x / 2) * (u - u⁻¹))) := by
    have h := (hasSum_expTerm (x * u / 2)).mul (hasSum_expTerm (-x / (2 * u)))
      (summable_mul_of_summable_norm hx hnx)
    have he : Real.exp (x * u / 2) * Real.exp (-x / (2 * u)) =
        Real.exp ((x / 2) * (u - u⁻¹)) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [he] at h
    exact h
  have hfiber := hprod.tsum_fiberwise (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
  have heq : (fun z : ℤ => ∑' (p : {p : ℕ × ℕ //
      (p.1 : ℤ) - (p.2 : ℤ) = z}), F p) =
      (fun z => besselJZ z x * u ^ z) := by
    funext z
    calc
      (∑' (p : {p : ℕ × ℕ // (p.1 : ℤ) - (p.2 : ℤ) = z}), F p) =
          ∑' m : ℕ, F (natDiffFiberEquiv z m) :=
        (natDiffFiberEquiv z).tsum_eq (fun p => F p.1) |>.symm
      _ = ∑' m : ℕ, besselTermZ z x m * u ^ z := by
        apply tsum_congr
        intro m
        exact natDiffFiber_term_zpow z x u hu m
      _ = (∑' m : ℕ, besselTermZ z x m) * u ^ z := tsum_mul_right
      _ = besselJZ z x * u ^ z := by rw [← besselJZ_eq_tsum]
  change HasSum (fun z : ℤ => ∑' (p : {p : ℕ × ℕ //
    (p.1 : ℤ) - (p.2 : ℤ) = z}), F p.1) _ at hfiber
  rw [heq] at hfiber
  exact hfiber

theorem summable_besselJZ_zpow (x u : ℝ) (hu : u ≠ 0) :
    Summable (fun z : ℤ => besselJZ z x * u ^ z) :=
  (hasSum_besselJZ_zpow x u hu).summable

@[simp] theorem tsum_besselJZ_zpow (x u : ℝ) (hu : u ≠ 0) :
    (∑' z : ℤ, besselJZ z x * u ^ z) = Real.exp ((x / 2) * (u - u⁻¹)) :=
  (hasSum_besselJZ_zpow x u hu).tsum_eq

lemma norm_besselJZ_le_exp (z : ℤ) (x : ℝ) :
    ‖besselJZ z x‖ ≤
      Real.exp (‖x‖ / 2) * Real.exp ((‖x‖ / 2) ^ 2) := by
  have hr : 0 ≤ ‖x‖ / 2 := by positivity
  have hterm (n : ℕ) : ‖besselJ n x‖ ≤
      Real.exp (‖x‖ / 2) * Real.exp ((‖x‖ / 2) ^ 2) := by
    calc
      ‖besselJ n x‖ ≤ ((‖x‖ / 2) ^ n / Nat.factorial n) *
          Real.exp ((‖x‖ / 2) ^ 2) := norm_besselJ_le n x
      _ ≤ Real.exp (‖x‖ / 2) * Real.exp ((‖x‖ / 2) ^ 2) := by
        exact mul_le_mul_of_nonneg_right
          (Real.pow_div_factorial_le_exp (‖x‖ / 2) hr n) (Real.exp_pos _).le
  cases z with
  | ofNat n => exact hterm n
  | negSucc n =>
      simpa only [besselJZ_negSucc, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul] using hterm (n + 1)

lemma summable_besselJZ_add (a : ℤ) (x : ℝ) :
    Summable (fun k : ℤ => besselJZ (k + a) x) := by
  simpa only [Function.comp_def, Equiv.coe_addRight] using
    ((Equiv.addRight a).summable_iff).2 (summable_besselJZ x)

lemma summable_besselJZ_mul_add_add (a b : ℤ) (x : ℝ) :
    Summable (fun k : ℤ => besselJZ (k + a) x * besselJZ (k + b) x) := by
  let C : ℝ := Real.exp (‖x‖ / 2) * Real.exp ((‖x‖ / 2) ^ 2)
  apply Summable.of_norm_bounded (g := fun k : ℤ => C * ‖besselJZ (k + a) x‖)
    (((summable_besselJZ_add a x).norm).mul_left C)
  intro k
  rw [norm_mul]
  calc
    ‖besselJZ (k + a) x‖ * ‖besselJZ (k + b) x‖ ≤
        ‖besselJZ (k + a) x‖ * C := by
      exact mul_le_mul_of_nonneg_left (norm_besselJZ_le_exp (k + b) x) (norm_nonneg _)
    _ = C * ‖besselJZ (k + a) x‖ := mul_comm _ _

/-- The full bilateral Bessel Gram sum at lag `n`. -/
noncomputable def besselGram (n : ℤ) (x : ℝ) : ℝ :=
  ∑' k : ℤ, besselJZ k x * besselJZ (k + n) x

lemma summable_besselGramTerm (n : ℤ) (x : ℝ) :
    Summable (fun k : ℤ => besselJZ k x * besselJZ (k + n) x) := by
  simpa only [add_zero] using summable_besselJZ_mul_add_add 0 n x

lemma tsum_besselGram_shift (a n : ℤ) (x : ℝ) :
    (∑' k : ℤ, besselJZ (k + a) x * besselJZ (k + a + n) x) = besselGram n x := by
  exact (Equiv.addRight a).tsum_eq (fun k : ℤ => besselJZ k x * besselJZ (k + n) x)

lemma tsum_besselJZ_pred_mul (n : ℤ) (x : ℝ) :
    (∑' k : ℤ, besselJZ (k - 1) x * besselJZ (k + n) x) = besselGram (n + 1) x := by
  calc
    (∑' k : ℤ, besselJZ (k - 1) x * besselJZ (k + n) x) =
        ∑' k : ℤ, besselJZ (k + -1) x * besselJZ (k + -1 + (n + 1)) x := by
      apply tsum_congr
      intro k
      ring
    _ = besselGram (n + 1) x := tsum_besselGram_shift (-1) (n + 1) x

lemma tsum_besselJZ_succ_mul (n : ℤ) (x : ℝ) :
    (∑' k : ℤ, besselJZ (k + 1) x * besselJZ (k + n) x) = besselGram (n - 1) x := by
  calc
    (∑' k : ℤ, besselJZ (k + 1) x * besselJZ (k + n) x) =
        ∑' k : ℤ, besselJZ (k + 1) x * besselJZ (k + 1 + (n - 1)) x := by
      apply tsum_congr
      intro k
      ring
    _ = besselGram (n - 1) x := tsum_besselGram_shift 1 (n - 1) x

lemma tsum_besselJZ_mul_pred (n : ℤ) (x : ℝ) :
    (∑' k : ℤ, besselJZ k x * besselJZ (k + n - 1) x) = besselGram (n - 1) x := by
  calc
    (∑' k : ℤ, besselJZ k x * besselJZ (k + n - 1) x) =
        ∑' k : ℤ, besselJZ (k + 0) x * besselJZ (k + 0 + (n - 1)) x := by
      apply tsum_congr
      intro k
      ring
    _ = besselGram (n - 1) x := tsum_besselGram_shift 0 (n - 1) x

lemma tsum_besselJZ_mul_succ (n : ℤ) (x : ℝ) :
    (∑' k : ℤ, besselJZ k x * besselJZ (k + n + 1) x) = besselGram (n + 1) x := by
  calc
    (∑' k : ℤ, besselJZ k x * besselJZ (k + n + 1) x) =
        ∑' k : ℤ, besselJZ (k + 0) x * besselJZ (k + 0 + (n + 1)) x := by
      apply tsum_congr
      intro k
      ring
    _ = besselGram (n + 1) x := tsum_besselGram_shift 0 (n + 1) x

/-- At nonzero lag the bilateral Bessel Gram sum vanishes.  This is the
recurrence form of the Bessel Parseval identity. -/
theorem besselGram_eq_zero_of_ne_zero {n : ℤ} (hn : n ≠ 0) (x : ℝ) :
    besselGram n x = 0 := by
  let A : ℤ → ℝ := fun k => besselJZ k x * besselJZ (k + n - 1) x
  let B : ℤ → ℝ := fun k => besselJZ k x * besselJZ (k + n + 1) x
  let C : ℤ → ℝ := fun k => besselJZ (k - 1) x * besselJZ (k + n) x
  let D : ℤ → ℝ := fun k => besselJZ (k + 1) x * besselJZ (k + n) x
  have hA : Summable A := by
    simpa only [A, zero_add, add_zero, sub_eq_add_neg, add_assoc] using
      summable_besselJZ_mul_add_add 0 (n - 1) x
  have hB : Summable B := by
    simpa only [B, zero_add, add_zero, add_assoc] using
      summable_besselJZ_mul_add_add 0 (n + 1) x
  have hC : Summable C := summable_besselJZ_mul_add_add (-1) n x
  have hD : Summable D := summable_besselJZ_mul_add_add 1 n x
  have hpoint (k : ℤ) :
      2 * (n : ℝ) * (besselJZ k x * besselJZ (k + n) x) =
        x * ((A k + B k) - (C k + D k)) := by
    have hk := besselJZ_threeTermRecurrence x k
    have hkn := besselJZ_threeTermRecurrence x (k + n)
    simp only [A, B, C, D]
    push_cast at hk hkn ⊢
    linear_combination besselJZ k x * hkn - besselJZ (k + n) x * hk
  have heq : 2 * (n : ℝ) * besselGram n x = 0 := by
    calc
      2 * (n : ℝ) * besselGram n x =
          ∑' k : ℤ, 2 * (n : ℝ) * (besselJZ k x * besselJZ (k + n) x) := by
        rw [besselGram, tsum_mul_left]
      _ = ∑' k : ℤ, x * ((A k + B k) - (C k + D k)) := tsum_congr hpoint
      _ = x * ∑' k : ℤ, ((A k + B k) - (C k + D k)) := tsum_mul_left
      _ = x * (((∑' k : ℤ, A k) + (∑' k : ℤ, B k)) -
          ((∑' k : ℤ, C k) + (∑' k : ℤ, D k))) := by
        rw [(hA.add hB).tsum_sub (hC.add hD), hA.tsum_add hB, hC.tsum_add hD]
      _ = 0 := by
        simp only [A, B, C, D, tsum_besselJZ_mul_pred, tsum_besselJZ_mul_succ,
          tsum_besselJZ_pred_mul, tsum_besselJZ_succ_mul]
        ring
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hmul : 2 * (n : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hnR
  exact (mul_eq_zero.mp heq).resolve_left hmul

/-- Parametrization of the fiber `(a,b) ↦ b-a` over `n` by the first index. -/
def intDiffFiberEquiv (n : ℤ) : ℤ ≃ {p : ℤ × ℤ // p.2 - p.1 = n} where
  toFun k := ⟨(k, k + n), by ring⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨a, b⟩, hp⟩
    apply Subtype.ext
    simp only
    apply Prod.ext <;> simp
    all_goals omega

/-- The zero-lag bilateral Bessel Gram sum is one. -/
theorem besselGram_zero (x : ℝ) : besselGram 0 x = 1 := by
  have hnorm : Summable (fun z : ℤ => ‖besselJZ z x‖) := (summable_besselJZ x).norm
  have hprod : HasSum (fun p : ℤ × ℤ => besselJZ p.1 x * besselJZ p.2 x) 1 := by
    simpa only [mul_one] using (hasSum_besselJZ x).mul (hasSum_besselJZ x)
      (summable_mul_of_summable_norm hnorm hnorm)
  have hfiber := hprod.tsum_fiberwise (fun p : ℤ × ℤ => p.2 - p.1)
  have heq : (fun n : ℤ => ∑' (p : {p : ℤ × ℤ // p.2 - p.1 = n}),
      besselJZ p.1.1 x * besselJZ p.1.2 x) = (fun n => besselGram n x) := by
    funext n
    calc
      (∑' (p : {p : ℤ × ℤ // p.2 - p.1 = n}),
          besselJZ p.1.1 x * besselJZ p.1.2 x) =
          ∑' k : ℤ, besselJZ ((intDiffFiberEquiv n k).1.1) x *
            besselJZ ((intDiffFiberEquiv n k).1.2) x :=
        (intDiffFiberEquiv n).tsum_eq
          (fun p => besselJZ p.1.1 x * besselJZ p.1.2 x) |>.symm
      _ = ∑' k : ℤ, besselJZ k x * besselJZ (k + n) x := by
        apply tsum_congr
        intro k
        rfl
      _ = besselGram n x := rfl
  change HasSum (fun n : ℤ => ∑' (p : {p : ℤ × ℤ // p.2 - p.1 = n}),
    besselJZ p.1.1 x * besselJZ p.1.2 x) 1 at hfiber
  rw [heq] at hfiber
  have hsum := hfiber.tsum_eq
  rw [tsum_eq_single 0 (fun n hn => besselGram_eq_zero_of_ne_zero hn x)] at hsum
  exact hsum

/-- The complete Parseval/Gram identity for integer-order Bessel functions. -/
theorem besselGram_eq_delta (n : ℤ) (x : ℝ) :
    besselGram n x = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    exact besselGram_zero x
  · rw [if_neg hn]
    exact besselGram_eq_zero_of_ne_zero hn x

end LargestTypicalDegrees
