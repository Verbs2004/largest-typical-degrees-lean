/-
The mixed-sign `K * dL/dt` series, evaluated by a summable Fubini argument.
-/
import BesselExpLommel
import BooMixedDerivative

set_option maxHeartbeats 1000000

noncomputable section

open scoped BigOperators Topology Nat Real Complex
open Filter MeasureTheory Finset

namespace LargestTypicalDegrees

/-- Reindexing of a three-index mixed-sign series. -/
def booMixedReindex : (ℕ × (ℕ × ℕ)) ≃ (ℕ × (ℕ × ℕ)) where
  toFun q := (q.2.1, (q.1, q.2.2))
  invFun q := (q.2.1, (q.1, q.2.2))
  left_inv q := by cases q; rfl
  right_inv q := by cases q; rfl

/-- The triple array used to evaluate mixed `K * dL/dt`. -/
noncomputable def booMixedArray (a b : ℕ) (t : ℝ) :
    ℕ × (ℕ × ℕ) → ℝ :=
  fun q => besselJ (a + q.2.1 + 1) (2 * t) *
    (t ^ (q.1 + b) / ((Nat.factorial q.1 : ℝ) * (Nat.factorial b : ℝ)) *
      besselTerm (q.1 + q.2.1 + 1) (2 * t) q.2.2)

lemma summable_booMixedArray (a b : ℕ) (t : ℝ) :
    Summable (booMixedArray a b t) := by
  let C : ℝ := Real.exp (‖2 * t‖ / 2) * Real.exp ((‖2 * t‖ / 2) ^ 2)
  let C₀ : ℝ := |t ^ b / (Nat.factorial b : ℝ)| * C
  let A : ℕ → ℝ := fun k => (|t| ^ 2) ^ k / (Nat.factorial k : ℝ)
  let B : ℕ → ℝ := fun s => |t| ^ (s + 1) / (Nat.factorial (s + 1) : ℝ)
  let D : ℕ → ℝ := fun m => (|t| ^ 2) ^ m / (Nat.factorial m : ℝ)
  have hA : Summable A := Real.summable_pow_div_factorial (|t| ^ 2)
  have hB : Summable B := (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial |t|)
  have hD : Summable D := Real.summable_pow_div_factorial (|t| ^ 2)
  have hAnorm : Summable (fun k => ‖A k‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ A _ by positivity)] using hA
  have hBnorm : Summable (fun s => ‖B s‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ B _ by positivity)] using hB
  have hDnorm : Summable (fun m => ‖D m‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ D _ by positivity)] using hD
  have hprod : Summable (fun q : ℕ × (ℕ × ℕ) => C₀ * A q.1 * B q.2.1 * D q.2.2) := by
    have h₁ := summable_mul_of_summable_norm hBnorm hDnorm
    have h₂ : Summable (fun p : ℕ × (ℕ × ℕ) => A p.1 * (B p.2.1 * D p.2.2)) :=
      hA.mul_of_nonneg h₁ (fun _ => by positivity) (fun _ => by positivity)
    simpa only [mul_assoc] using h₂.mul_left C₀
  apply Summable.of_norm_bounded hprod
  rintro ⟨k, s, m⟩
  have hJ := norm_besselJZ_le_exp ((a + s + 1 : ℕ) : ℤ) (2 * t)
  have hterm := norm_besselTerm_le (k + s + 1) (2 * t) m
  have hnorm : ‖2 * t‖ / 2 = |t| := by rw [norm_mul]; norm_num
  rw [hnorm] at hterm
  have hfact : |t| ^ (k + s + 1) / (Nat.factorial (k + s + 1) : ℝ) ≤
      |t| ^ (k + s + 1) / (Nat.factorial (s + 1) : ℝ) := by
    apply div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) (by positivity)
    exact_mod_cast Nat.factorial_le (by omega)
  have hpow : |t| ^ (k + s + 1) = |t| ^ k * |t| ^ (s + 1) := by
    simp only [pow_add]
    ring
  have hdot : ‖t ^ (k + b) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ))‖ ≤
      |t ^ b / (Nat.factorial b : ℝ)| * (|t| ^ k / (Nat.factorial k : ℝ)) := by
    rw [pow_add]
    simp only [norm_div, norm_mul, norm_pow, Real.norm_eq_abs, abs_pow,
      abs_of_nonneg (show (0 : ℝ) ≤ (Nat.factorial k : ℝ) by positivity),
      abs_of_nonneg (show (0 : ℝ) ≤ (Nat.factorial b : ℝ) by positivity)]
    have hb : ‖t ^ b / (Nat.factorial b : ℝ)‖ = |t| ^ b / (Nat.factorial b : ℝ) := by
      simp [norm_div, norm_pow, Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ (Nat.factorial b : ℝ) by positivity)]
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (Nat.factorial b : ℝ) by positivity), abs_pow]
    ring_nf
    exact le_rfl
  let X : ℝ := (|t| ^ k * |t| ^ (s + 1) / (Nat.factorial (s + 1) : ℝ)) *
    ((|t| ^ 2) ^ m / (Nat.factorial m : ℝ))
  change ‖booMixedArray a b t (k, (s, m))‖ ≤ C₀ * A k * B s * D m
  dsimp [booMixedArray]
  rw [abs_mul, abs_mul]
  calc
    ‖besselJ (a + s + 1) (2 * t)‖ *
        (‖t ^ (k + b) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ))‖ *
          ‖besselTerm (k + s + 1) (2 * t) m‖) ≤
        C * ((|t ^ b / (Nat.factorial b : ℝ)| * (|t| ^ k / (Nat.factorial k : ℝ))) *
          ((|t| ^ (k + s + 1) / (Nat.factorial (k + s + 1) : ℝ)) *
            ((|t| ^ 2) ^ m / (Nat.factorial m : ℝ)))) := by
      gcongr
      · exact hJ
    _ ≤ C₀ * A k * B s * D m := by
      have hmain : (|t| ^ (k + s + 1) / (Nat.factorial (k + s + 1) : ℝ) *
          (((|t| ^ 2) ^ m) / (Nat.factorial m : ℝ))) ≤ X := by
        calc
          _ ≤ (|t| ^ (k + s + 1) / (Nat.factorial (s + 1) : ℝ)) *
              (((|t| ^ 2) ^ m) / (Nat.factorial m : ℝ)) :=
            mul_le_mul_of_nonneg_right hfact (by positivity)
          _ = X := by dsimp [X]; rw [hpow]
      have hrewrite : C₀ * A k * B s * D m =
          C * ((|t ^ b / (Nat.factorial b : ℝ)| * (|t| ^ k / (Nat.factorial k : ℝ))) * X) := by
        simp only [C₀, A, B, D, X]
        ring
      rw [hrewrite]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmain (by positivity)) (by positivity)


lemma booMixedKRow_summable (a b : ℕ) (t : ℝ) (k : ℕ) :
    Summable (fun q : ℕ × ℕ => booMixedArray a b t (k, q)) := by
  apply (summable_booMixedArray a b t).comp_injective
  intro x y hxy
  cases hxy
  rfl

lemma booMixedKRow_eval (a b : ℕ) (t : ℝ) (k : ℕ) :
    (∑' q : ℕ × ℕ, booMixedArray a b t (k, q)) =
      t ^ (k + b) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ)) *
        besselProjection (a : ℤ) (k : ℤ) t := by
  have h := (booMixedKRow_summable a b t k).tsum_prod
  change (∑' q : ℕ × ℕ, booMixedArray a b t (k, q)) = _
  rw [h]
  have hinner (s : ℕ) : (∑' m : ℕ, booMixedArray a b t (k, (s, m))) =
      t ^ (k + b) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ)) *
        (besselJ (a + s + 1) (2 * t) * besselJ (k + s + 1) (2 * t)) := by
    simp_rw [show ∀ m : ℕ, booMixedArray a b t (k, (s, m)) =
      (t ^ (k + b) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ))) *
        (besselJ (a + s + 1) (2 * t) * besselTerm (k + s + 1) (2 * t) m) from
      fun m => by dsimp [booMixedArray]; ring]
    simp only [besselJ]
    rw [tsum_mul_left, tsum_mul_left]
  simp_rw [hinner]
  rw [tsum_mul_left]
  congr 1


lemma booMixedSRow_summable (a b : ℕ) (t : ℝ) (s : ℕ) :
    Summable (fun q : ℕ × ℕ => booMixedArray a b t (booMixedReindex (s, q))) := by
  have h := (booMixedReindex.summable_iff).2 (summable_booMixedArray a b t)
  apply h.comp_injective
  intro x y hxy
  cases hxy
  rfl

lemma booMixedSRow_eval (a b : ℕ) (t : ℝ) (s : ℕ) :
    (∑' q : ℕ × ℕ, booMixedArray a b t (booMixedReindex (s, q))) =
      besselJ (a + s + 1) (2 * t) *
        (t ^ b / (Nat.factorial b : ℝ) * t ^ (s + 1) / (Nat.factorial (s + 1) : ℝ)) := by
  have h := (booMixedSRow_summable a b t s).tsum_prod
  change (∑' q : ℕ × ℕ, booMixedArray a b t (booMixedReindex (s, q))) = _
  rw [h]
  have hinner (k : ℕ) : (∑' m : ℕ, booMixedArray a b t (booMixedReindex (s, (k, m)))) =
      besselJ (a + s + 1) (2 * t) *
        (t ^ b / (Nat.factorial b : ℝ) *
          (expWeight t k * besselJ (k + s + 1) (2 * t))) := by
    simp_rw [show ∀ m : ℕ, booMixedArray a b t (booMixedReindex (s, (k, m))) =
      besselJ (a + s + 1) (2 * t) * (t ^ b / (Nat.factorial b : ℝ) *
        (expWeight t k * besselTerm (k + s + 1) (2 * t) m)) from
      fun m => by dsimp [booMixedArray, booMixedReindex, expWeight]; ring]
    simp only [besselJ]
    rw [tsum_mul_left, tsum_mul_left, tsum_mul_left]
  simp_rw [hinner]
  rw [tsum_mul_left, tsum_mul_left]
  convert congrArg (fun x : ℝ => besselJ (a + s + 1) (2 * t) *
    (t ^ b / (Nat.factorial b : ℝ) * x)) (tsum_expWeight_besselJ (s + 1) t) using 1 <;>
    ring

/-- Summability of the mixed `K * dL/dt` series. -/
lemma summable_mixed_K_mul_dotL (a b : ℕ) (t : ℝ) :
    Summable (fun k : ℕ => booCorrelationSite t (a : ℤ) (k : ℤ) *
      (t ^ (k + b) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ)))) := by
  apply (summable_booMixedArray a b t).prod.congr
  intro k
  rw [booMixedKRow_eval, booCorrelationSite_ofNat_ofNat, mul_comm]

/-- **Closed form of mixed `K * dL/dt`.** -/
theorem tsum_mixed_K_mul_dotL (a b : ℕ) (t : ℝ) :
    (∑' k : ℕ, booCorrelationSite t (a : ℤ) (k : ℤ) *
      (t ^ (k + b) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ)))) =
      t ^ b / (Nat.factorial b : ℝ) *
        (t ^ a / (Nat.factorial a : ℝ) - besselJ a (2 * t)) := by
  have hT := summable_booMixedArray a b t
  have hK : (∑' q : ℕ × (ℕ × ℕ), booMixedArray a b t q) =
      ∑' k : ℕ, booCorrelationSite t (a : ℤ) (k : ℤ) *
        (t ^ (k + b) / ((Nat.factorial k : ℝ) * (Nat.factorial b : ℝ))) := by
    rw [hT.tsum_prod]
    apply tsum_congr
    intro k
    rw [booMixedKRow_eval, booCorrelationSite_ofNat_ofNat, mul_comm]
  have hS : (∑' q : ℕ × (ℕ × ℕ), booMixedArray a b t (booMixedReindex q)) =
      t ^ b / (Nat.factorial b : ℝ) *
        (t ^ a / (Nat.factorial a : ℝ) - besselJ a (2 * t)) := by
    have hre := (booMixedReindex.summable_iff).2 hT
    change (∑' q : ℕ × (ℕ × ℕ), (booMixedArray a b t ∘ booMixedReindex) q) = _
    rw [hre.tsum_prod]
    have hterm (s : ℕ) : (∑' q : ℕ × ℕ, booMixedArray a b t (booMixedReindex (s, q))) =
        t ^ b / (Nat.factorial b : ℝ) *
          (t * (lommelWeight 1 t s * besselJ (a + s + 1) (2 * t))) := by
      rw [booMixedSRow_eval]
      dsimp [lommelWeight]
      rw [Nat.factorial_succ]
      push_cast
      ring
    change (∑' s : ℕ, ∑' q : ℕ × ℕ, booMixedArray a b t (booMixedReindex (s, q))) = _
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_shiftedLommel]
  rw [← hS, ← hK]
  exact (booMixedReindex.tsum_eq _).symm

end LargestTypicalDegrees
