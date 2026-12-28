/-
Idempotence of the BOO Bessel projection kernel.  The proof uses the
bilateral Gram identity and proves absolute convergence of the triple sum
before rearranging it.
-/
import BesselBilinear

open scoped BigOperators Topology Nat
open Finset Filter

namespace LargestTypicalDegrees

/-- A shifted tail coordinate of the Bessel array. -/
noncomputable def besselTail (p : ℤ) (x : ℝ) (a : ℕ) : ℝ :=
  besselJZ (p + ((a + 1 : ℕ) : ℤ)) x

lemma summable_besselTail (p : ℤ) (x : ℝ) : Summable (besselTail p x) := by
  have hi : Function.Injective (fun a : ℕ => p + ((a + 1 : ℕ) : ℤ)) := by
    intro a b hab
    dsimp at hab
    omega
  change Summable (fun a : ℕ => besselJZ (p + ((a + 1 : ℕ) : ℤ)) x)
  simpa only [Function.comp_def] using (summable_besselJZ x).comp_injective hi

/-- The projection kernel with the Bessel argument `x` exposed. -/
noncomputable def besselProjectionX (p q : ℤ) (x : ℝ) : ℝ :=
  ∑' a : ℕ, besselTail p x a * besselTail q x a

lemma besselProjectionX_eq (p q : ℤ) (t : ℝ) :
    besselProjectionX p q (2 * t) = besselProjection p q t := rfl

lemma summable_besselTail_mul (p q : ℤ) (x : ℝ) :
    Summable (fun a : ℕ => besselTail p x a * besselTail q x a) := by
  change Summable (besselProjectionTermZ p q x)
  exact summable_besselProjectionTermZ p q x

/-- Reassociation of the indices in the triple sum. -/
def besselTripleIndexEquiv : (ℕ × ℕ) × ℤ ≃ (ℕ × ℤ) × ℕ where
  toFun z := ((z.1.1, z.2), z.1.2)
  invFun z := ((z.1.1, z.2), z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The triple product whose sum is the square of the Bessel kernel. -/
noncomputable def besselTriple (p q : ℤ) (x : ℝ) : (ℕ × ℕ) × ℤ → ℝ :=
  fun z =>
    (besselTail p x z.1.1 * besselTail z.2 x z.1.1) *
      (besselTail z.2 x z.1.2 * besselTail q x z.1.2)

lemma summable_besselTriple (p q : ℤ) (x : ℝ) : Summable (besselTriple p q x) := by
  let C : ℝ := Real.exp (‖x‖ / 2) * Real.exp ((‖x‖ / 2) ^ 2)
  let W : ℤ → ℕ → ℝ := fun s a => ‖besselTail s x a‖
  let A : ℕ × ℤ → ℝ := fun z => W p z.1 * ‖besselTail z.2 x z.1‖
  let B : ℕ → ℝ := fun b => W q b * C
  have hC : 0 ≤ C := by positivity
  have hW (s : ℤ) : Summable (W s) := (summable_besselTail s x).norm
  have hArow (a : ℕ) : Summable (fun r : ℤ => A (a, r)) := by
    exact ((summable_besselJZ_add ((a + 1 : ℕ) : ℤ) x).norm).mul_left (W p a)
  have hAtsum : (fun a : ℕ => ∑' r : ℤ, A (a, r)) =
      (fun a => W p a * ∑' z : ℤ, ‖besselJZ z x‖) := by
    funext a
    change (∑' r : ℤ, W p a * ‖besselTail r x a‖) = _
    rw [tsum_mul_left]
    congr 1
    simpa only [A, besselTail, Equiv.coe_addRight] using
      (Equiv.addRight ((a + 1 : ℕ) : ℤ)).tsum_eq (fun z : ℤ => ‖besselJZ z x‖)
  have hArows : Summable (fun a : ℕ => ∑' r : ℤ, A (a, r)) := by
    rw [hAtsum]
    exact (hW p).mul_right _
  have hA0 : 0 ≤ A := by
    intro z
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hA : Summable A := (summable_prod_of_nonneg hA0).2 ⟨hArow, hArows⟩
  have hB : Summable B := (hW q).mul_right C
  have hB0 : 0 ≤ B := by
    intro b
    exact mul_nonneg (norm_nonneg _) hC
  have hAB : Summable (fun z : (ℕ × ℤ) × ℕ => A z.1 * B z.2) :=
    hA.mul_of_nonneg hB hA0 hB0
  have hmajorant : Summable (fun z : (ℕ × ℕ) × ℤ =>
      A (besselTripleIndexEquiv z).1 * B (besselTripleIndexEquiv z).2) := by
    simpa only [Function.comp_def] using
      (besselTripleIndexEquiv.summable_iff).2 hAB
  apply Summable.of_norm_bounded hmajorant
  rintro ⟨⟨a, b⟩, r⟩
  simp only [besselTriple, besselTripleIndexEquiv, A, B, W, norm_mul]
  calc
    ‖besselTail p x a‖ * ‖besselTail r x a‖ *
        (‖besselTail r x b‖ * ‖besselTail q x b‖) ≤
      ‖besselTail p x a‖ * ‖besselTail r x a‖ * (C * ‖besselTail q x b‖) := by
        gcongr
        exact norm_besselJZ_le_exp (r + ((b + 1 : ℕ) : ℤ)) x
    _ = (‖besselTail p x a‖ * ‖besselTail r x a‖) *
        (‖besselTail q x b‖ * C) := by ring


lemma tsum_besselTriple_middle (p q : ℤ) (x : ℝ) (a b : ℕ) :
    (∑' r : ℤ, besselTriple p q x ((a, b), r)) =
      (besselTail p x a * besselTail q x b) *
        besselGram ((b : ℤ) - (a : ℤ)) x := by
  have hshift := tsum_besselGram_shift ((a + 1 : ℕ) : ℤ) ((b : ℤ) - (a : ℤ)) x
  have hgram : (∑' r : ℤ, besselTail r x a * besselTail r x b) =
      besselGram ((b : ℤ) - (a : ℤ)) x := by
    calc
      (∑' r : ℤ, besselTail r x a * besselTail r x b) =
          ∑' r : ℤ, besselJZ (r + ((a + 1 : ℕ) : ℤ)) x *
            besselJZ (r + ((a + 1 : ℕ) : ℤ) + ((b : ℤ) - (a : ℤ))) x := by
        apply tsum_congr
        intro r
        simp only [besselTail]
        congr 2 <;> push_cast <;> ring
      _ = besselGram ((b : ℤ) - (a : ℤ)) x := hshift
  calc
    (∑' r : ℤ, besselTriple p q x ((a, b), r)) =
        ∑' r : ℤ, (besselTail p x a * besselTail q x b) *
          (besselTail r x a * besselTail r x b) := by
      apply tsum_congr
      intro r
      simp only [besselTriple]
      ring
    _ = (besselTail p x a * besselTail q x b) *
        ∑' r : ℤ, besselTail r x a * besselTail r x b := tsum_mul_left
    _ = (besselTail p x a * besselTail q x b) *
        besselGram ((b : ℤ) - (a : ℤ)) x := by rw [hgram]

lemma tsum_besselTriple_middle_of_ne {a b : ℕ} (hab : b ≠ a) (p q : ℤ) (x : ℝ) :
    (∑' r : ℤ, besselTriple p q x ((a, b), r)) = 0 := by
  rw [tsum_besselTriple_middle]
  have hcast : (b : ℤ) - (a : ℤ) ≠ 0 := by
    intro h
    apply hab
    exact_mod_cast sub_eq_zero.mp h
  rw [besselGram_eq_zero_of_ne_zero hcast, mul_zero]

lemma tsum_besselTriple_middle_self (p q : ℤ) (x : ℝ) (a : ℕ) :
    (∑' r : ℤ, besselTriple p q x ((a, a), r)) =
      besselTail p x a * besselTail q x a := by
  rw [tsum_besselTriple_middle]
  simp only [sub_self, besselGram_zero, mul_one]

/-- The exposed-argument Bessel kernel is idempotent under matrix composition. -/
theorem besselProjectionX_idempotent (p q : ℤ) (x : ℝ) :
    (∑' r : ℤ, besselProjectionX p r x * besselProjectionX r q x) =
      besselProjectionX p q x := by
  let T := besselTriple p q x
  have hT : Summable T := summable_besselTriple p q x
  have htotal : (∑' z : (ℕ × ℕ) × ℤ, T z) = besselProjectionX p q x := by
    calc
      (∑' z : (ℕ × ℕ) × ℤ, T z) = ∑' ab : ℕ × ℕ, ∑' r : ℤ, T (ab, r) :=
        hT.tsum_prod
      _ = ∑' a : ℕ, ∑' b : ℕ, ∑' r : ℤ, T ((a, b), r) := hT.prod.tsum_prod
      _ = ∑' a : ℕ, besselTail p x a * besselTail q x a := by
        apply tsum_congr
        intro a
        rw [tsum_eq_single a (fun b hb => tsum_besselTriple_middle_of_ne hb p q x)]
        exact tsum_besselTriple_middle_self p q x a
      _ = besselProjectionX p q x := rfl
  have hsquare : (∑' r : ℤ, besselProjectionX p r x * besselProjectionX r q x) =
      ∑' z : (ℕ × ℕ) × ℤ, T z := by
    calc
      (∑' r : ℤ, besselProjectionX p r x * besselProjectionX r q x) =
          ∑' r : ℤ, ∑' ab : ℕ × ℕ, T (ab, r) := by
        apply tsum_congr
        intro r
        change (∑' a : ℕ, besselTail p x a * besselTail r x a) *
          (∑' b : ℕ, besselTail r x b * besselTail q x b) = _
        exact tsum_mul_tsum_of_summable_norm (summable_besselTail_mul p r x).norm
          (summable_besselTail_mul r q x).norm
      _ = ∑' ab : ℕ × ℕ, ∑' r : ℤ, T (ab, r) := by
        apply Summable.tsum_comm (f := fun ab r => T (ab, r))
        apply hT.congr
        rintro ⟨ab, r⟩
        rfl
      _ = ∑' z : (ℕ × ℕ) × ℤ, T z := hT.tsum_prod.symm
  exact hsquare.trans htotal

/-- Matrix idempotence of the actual BOO kernel from `BesselInt`. -/
theorem tsum_besselProjection_mul (p q : ℤ) (t : ℝ) :
    (∑' r : ℤ, besselProjection p r t * besselProjection r q t) =
      besselProjection p q t := by
  simpa only [← besselProjectionX_eq] using besselProjectionX_idempotent p q (2 * t)


theorem summable_besselProjectionX_mul (p q : ℤ) (x : ℝ) :
    Summable (fun r : ℤ => besselProjectionX p r x * besselProjectionX r q x) := by
  have hswap := (summable_besselTriple p q x).prod_symm
  have hrows := hswap.prod
  apply hrows.congr
  intro r
  change (∑' ab : ℕ × ℕ, besselTriple p q x (ab, r)) = _
  symm
  change (∑' a : ℕ, besselTail p x a * besselTail r x a) *
    (∑' b : ℕ, besselTail r x b * besselTail q x b) = _
  exact tsum_mul_tsum_of_summable_norm (summable_besselTail_mul p r x).norm
    (summable_besselTail_mul r q x).norm

theorem summable_besselProjection_mul (p q : ℤ) (t : ℝ) :
    Summable (fun r : ℤ => besselProjection p r t * besselProjection r q t) := by
  simpa only [← besselProjectionX_eq] using summable_besselProjectionX_mul p q (2 * t)

theorem hasSum_besselProjection_mul (p q : ℤ) (t : ℝ) :
    HasSum (fun r : ℤ => besselProjection p r t * besselProjection r q t)
      (besselProjection p q t) := by
  have h := (summable_besselProjection_mul p q t).hasSum
  rwa [tsum_besselProjection_mul] at h

/-- The diagonal is the squared-norm row sum of the symmetric kernel. -/
theorem besselProjection_diag_eq_tsum_sq (p : ℤ) (t : ℝ) :
    besselProjection p p t = ∑' r : ℤ, (besselProjection p r t) ^ 2 := by
  rw [← tsum_besselProjection_mul p p t]
  apply tsum_congr
  intro r
  rw [besselProjection_comm p r t]
  ring

theorem summable_besselProjection_sq (p : ℤ) (t : ℝ) :
    Summable (fun r : ℤ => (besselProjection p r t) ^ 2) := by
  have h := summable_besselProjection_mul p p t
  apply h.congr
  intro r
  rw [besselProjection_comm p r t]
  ring

/-- Every diagonal entry of the Bessel projection lies in `[0,1]`. -/
theorem besselProjection_diag_le_one (p : ℤ) (t : ℝ) :
    besselProjection p p t ≤ 1 := by
  have hsquare : (besselProjection p p t) ^ 2 ≤ besselProjection p p t := by
    calc
      (besselProjection p p t) ^ 2 ≤ ∑' r : ℤ, (besselProjection p r t) ^ 2 :=
        (summable_besselProjection_sq p t).le_tsum p
          (fun r _ => sq_nonneg (besselProjection p r t))
      _ = besselProjection p p t := (besselProjection_diag_eq_tsum_sq p t).symm
  have hnonneg := besselProjection_diag_nonneg p t
  nlinarith

theorem besselProjection_diag_mem_Icc (p : ℤ) (t : ℝ) :
    besselProjection p p t ∈ Set.Icc 0 1 :=
  ⟨besselProjection_diag_nonneg p t, besselProjection_diag_le_one p t⟩

end LargestTypicalDegrees
