import KroneckerAlmostSure

/-!
# Typical Kronecker logarithmic error

This file upgrades the normalized-limit reduction for typical Kronecker
coefficients to an actual `IsBigO` error statement.  The only entropy inputs
are the three rank-wise Plancherel information errors.  The logarithm of the
normalized Kronecker ratio is absorbed using its proved convergence to zero.
-/

namespace LargestTypicalDegrees

open scoped BigOperators Nat Classical Topology
open Finset Filter MeasureTheory Asymptotics

namespace RealCharacterTable

/-- Exact logarithmic error identity for a positive Kronecker coefficient. -/
theorem log_coeff_error_eq {n : ℕ} (T : RealCharacterTable (Sym n))
    (x : T.Triple) (H : ℝ)
    (hg : 0 < T.coeff x.1 x.2.1 x.2.2) :
    Real.log (T.coeff x.1 x.2.1 x.2.2 : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        (3 * H / 2) * Real.sqrt (n : ℝ) =
      -(1 / 2 : ℝ) *
        (((T.information x.1 - H * Real.sqrt (n : ℝ)) +
          (T.information x.2.1 - H * Real.sqrt (n : ℝ))) +
          (T.information x.2.2 - H * Real.sqrt (n : ℝ))) +
        Real.log (T.tripleRatio x) := by
  rw [T.log_coeff_eq_information x hg]
  have hcard : Nat.card (Sym n) = n.factorial := by
    change Nat.card (Equiv.Perm (Fin n)) = n.factorial
    rw [Nat.card_perm, Nat.card_fin]
  rw [hcard]
  ring

end RealCharacterTable

section DeterministicError

variable {E I₁ I₂ I₃ R L : ℕ → ℝ} {H : ℝ}

/-- A deterministic asymptotic algebra lemma: three `O(E)` information errors
and a logarithmic ratio tending to zero give an `O(E)` centered logarithmic
error, provided `1 ≤ |E|` eventually. -/
theorem isBigO_log_error_of_three_information_errors
    (hE : ∀ᶠ n in atTop, 1 ≤ ‖E n‖)
    (hI₁ : (fun n => I₁ n - H * Real.sqrt (n : ℝ)) =O[atTop] E)
    (hI₂ : (fun n => I₂ n - H * Real.sqrt (n : ℝ)) =O[atTop] E)
    (hI₃ : (fun n => I₃ n - H * Real.sqrt (n : ℝ)) =O[atTop] E)
    (hR : Tendsto R atTop (𝓝 0))
    (hEq : (fun n => -(1 / 2 : ℝ) *
      (((I₁ n - H * Real.sqrt (n : ℝ)) +
        (I₂ n - H * Real.sqrt (n : ℝ))) +
        (I₃ n - H * Real.sqrt (n : ℝ))) + R n) =ᶠ[atTop] L) :
    L =O[atTop] E := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hR 1 (by norm_num)
  have hRbound : ∀ᶠ n in atTop, ‖R n‖ ≤ (1 : ℝ) * ‖E n‖ := by
    filter_upwards [eventually_ge_atTop N, hE] with n hn hEn
    have hRn := (hN n hn).le
    simp only [Real.dist_eq, sub_zero, Real.norm_eq_abs, one_mul] at hRn ⊢
    exact hRn.trans hEn
  have hR0 : R =O[atTop] E := IsBigO.of_bound 1 hRbound
  have hsum := (hI₁.add hI₂).add hI₃
  exact (hsum.const_mul_left (-(1 / 2 : ℝ))).add hR0 |>.congr' hEq
    (EventuallyEq.refl _ _)

end DeterministicError

section Coupling

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (T : ∀ n, RealCharacterTable (Sym n))
variable (X : ∀ n, Ω → (T n).Triple)
variable [∀ n, MeasurableSpace (T n).Triple]
variable [∀ n, MeasurableSingletonClass (T n).Triple]

local instance instFintypeIndexTypicalKroneckerError (n : ℕ) :
    Fintype (T n).Index := (T n).fintypeIndex

/-- **Typical-Kronecker error reduction.**  Under any coupling of the rank-wise
product Plancherel laws, three almost-sure `O(E)` information errors imply the
same error scale for the centered logarithm of the Kronecker coefficient. -/
theorem ae_isBigO_log_coeff_error
    (hX : ∀ n, MeasurePreserving (X n) μ
      (RealCharacterTable.plancherelPMF (T n)).toMeasure)
    {H : ℝ} {E : ℕ → ℝ}
    (hE : ∀ᶠ n in atTop, 1 ≤ ‖E n‖)
    (hI₁ : ∀ᵐ ω ∂μ, (fun n =>
      (T n).information (X n ω).1 - H * Real.sqrt (n : ℝ)) =O[atTop] E)
    (hI₂ : ∀ᵐ ω ∂μ, (fun n =>
      (T n).information (X n ω).2.1 - H * Real.sqrt (n : ℝ)) =O[atTop] E)
    (hI₃ : ∀ᵐ ω ∂μ, (fun n =>
      (T n).information (X n ω).2.2 - H * Real.sqrt (n : ℝ)) =O[atTop] E) :
    ∀ᵐ ω ∂μ, (fun n =>
      Real.log ((T n).coeff (X n ω).1 (X n ω).2.1 (X n ω).2.2 : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        (3 * H / 2) * Real.sqrt (n : ℝ)) =O[atTop] E := by
  filter_upwards [hI₁, hI₂, hI₃, ae_eventually_coeff_pos T X hX,
    ae_tendsto_log_tripleRatio_zero T X hX] with ω hI1 hI2 hI3 hpos hR
  apply isBigO_log_error_of_three_information_errors hE hI1 hI2 hI3 hR
  filter_upwards [hpos] with n hn
  exact (RealCharacterTable.log_coeff_error_eq (T n) (X n ω) H hn).symm

/-- The error scale in the paper's typical-degree and typical-Kronecker
statements. -/
noncomputable def paperEntropyError (n : ℕ) : ℝ :=
  (n : ℝ) ^ ((1 : ℝ) / 4) * (Real.log ((n : ℝ) + 2)) ^ 3

/-- The paper's error scale is eventually at least one in norm. -/
theorem eventually_one_le_norm_paperEntropyError :
    ∀ᶠ n in atTop, 1 ≤ ‖paperEntropyError n‖ := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnreal : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow hnreal (by norm_num)
  have harg : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlog : 1 ≤ Real.log ((n : ℝ) + 2) := by
    apply (Real.le_log_iff_exp_le harg).2
    have he := Real.exp_one_lt_d9
    linarith
  have hlogpow : 1 ≤ (Real.log ((n : ℝ) + 2)) ^ 3 := one_le_pow₀ hlog
  have hprod : 1 ≤ paperEntropyError n := by
    unfold paperEntropyError
    have hmul : (1 : ℝ) * 1 ≤
        (n : ℝ) ^ ((1 : ℝ) / 4) * (Real.log ((n : ℝ) + 2)) ^ 3 :=
      mul_le_mul hpow hlogpow (by norm_num) (zero_le_one.trans hpow)
    simpa using hmul
  rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hprod)]
  exact hprod

/-- The typical-Kronecker reduction at the exact scale
`n^(1/4) * log(n+2)^3` appearing in the paper. -/
theorem ae_isBigO_log_coeff_paperError
    (hX : ∀ n, MeasurePreserving (X n) μ
      (RealCharacterTable.plancherelPMF (T n)).toMeasure)
    {H : ℝ}
    (hI₁ : ∀ᵐ ω ∂μ, (fun n =>
      (T n).information (X n ω).1 - H * Real.sqrt (n : ℝ)) =O[atTop]
        paperEntropyError)
    (hI₂ : ∀ᵐ ω ∂μ, (fun n =>
      (T n).information (X n ω).2.1 - H * Real.sqrt (n : ℝ)) =O[atTop]
        paperEntropyError)
    (hI₃ : ∀ᵐ ω ∂μ, (fun n =>
      (T n).information (X n ω).2.2 - H * Real.sqrt (n : ℝ)) =O[atTop]
        paperEntropyError) :
    ∀ᵐ ω ∂μ, (fun n =>
      Real.log ((T n).coeff (X n ω).1 (X n ω).2.1 (X n ω).2.2 : ℝ) -
        (1 / 2 : ℝ) * Real.log (n.factorial : ℝ) +
        (3 * H / 2) * Real.sqrt (n : ℝ)) =O[atTop] paperEntropyError := by
  exact ae_isBigO_log_coeff_error T X hX eventually_one_le_norm_paperEntropyError
    hI₁ hI₂ hI₃

end Coupling

end LargestTypicalDegrees
