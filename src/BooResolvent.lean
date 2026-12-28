/-
Entrywise BOO resolvent identities from the two Lommel evaluations.

The first part concerns two nonnegative Maya sites.  In this quadrant the BOO
correlation kernel is exactly the Bessel projection kernel, and the resolvent
sum runs over negative sites.  No operator-theoretic hypothesis is used.
-/
import BesselLommel
import BooLKernel
import BesselVacuumLaw

noncomputable section

open scoped BigOperators Topology Nat
open Finset Filter

namespace LargestTypicalDegrees

open PlancherelMaya

@[simp] lemma besselJZ_natCast' (n : ℕ) (x : ℝ) :
    besselJZ (n : ℤ) x = besselJ n x := rfl

@[simp] lemma besselJZ_natCast_add_one' (n : ℕ) (x : ℝ) :
    besselJZ ((n : ℤ) + 1) x = besselJ (n + 1) x := by
  convert besselJZ_natCast' (n + 1) x using 2 <;> push_cast <;> ring

@[simp] lemma besselJZ_one_add_natCast' (n : ℕ) (x : ℝ) :
    besselJZ (1 + (n : ℤ)) x = besselJ (n + 1) x := by
  rw [add_comm]
  exact besselJZ_natCast_add_one' n x

/-- Off-diagonal Bessel projection with one nonnegative and one negative site,
rewritten using nonnegative Bessel orders. -/
lemma besselProjection_ofNat_negSucc (i r : ℕ) (t : ℝ) :
    besselProjection (i : ℤ) (Int.negSucc r) t =
      t * ((-1 : ℝ) ^ r *
        (besselJ i (2 * t) * besselJ r (2 * t) +
          besselJ (i + 1) (2 * t) * besselJ (r + 1) (2 * t))) /
        ((i : ℝ) + r + 1) := by
  have hne : (i : ℤ) ≠ Int.negSucc r := by omega
  rw [besselProjection_eq_offDiag hne]
  have hshift : Int.negSucc r + 1 = -(r : ℤ) := by
    simp only [Int.negSucc_eq]
    push_cast
    ring
  rw [hshift, besselJZ_neg_natCast]
  simp only [besselJZ_negSucc, besselJZ_natCast', Int.cast_negSucc, Int.cast_natCast]
  have hi1 : besselJZ ((i : ℤ) + 1) (2 * t) = besselJ (i + 1) (2 * t) := by
    convert besselJZ_natCast' (i + 1) (2 * t) using 2 <;> push_cast <;> ring
  rw [hi1]
  push_cast
  ring

/-- The BOO `L`-kernel from a negative site to a nonnegative site. -/
lemma booLSite_negSucc_ofNat (r j : ℕ) (t : ℝ) :
    booLSite t (Int.negSucc r) (j : ℤ) =
      -t ^ (j + r + 1) /
        (((r : ℝ) + j + 1) * (Nat.factorial r : ℝ) * (Nat.factorial j : ℝ)) := by
  have hr : Int.negSucc r < 0 := Int.negSucc_lt_zero r
  have hrN : ¬ 0 ≤ Int.negSucc r := not_le_of_gt hr
  have hj : 0 ≤ (j : ℤ) := Int.natCast_nonneg j
  have hdist : (j : ℤ) - Int.negSucc r = (j + r + 1 : ℕ) := by
    simp only [Int.negSucc_eq]
    push_cast
    ring
  have hleft : -Int.negSucc r - 1 = (r : ℤ) := by
    simp only [Int.negSucc_eq]
    ring
  simp only [booLSite, hrN, hj, if_neg, if_pos, hdist, hleft]
  simp only [Int.toNat_natCast, Int.cast_natCast, Int.cast_add, Int.cast_one,
    Int.cast_negSucc]
  push_cast
  rw [show (-((r : ℝ) + 1) - j) * (Nat.factorial r : ℝ) * (Nat.factorial j : ℝ) =
      -(((r : ℝ) + j + 1) * (Nat.factorial r : ℝ) * (Nat.factorial j : ℝ)) by ring]
  simp only [div_neg]
  ring

/-- One negative-site summand in the positive-quadrant BOO resolvent. -/
noncomputable def booNegativeResolventTerm (t : ℝ) (i j r : ℕ) : ℝ :=
  ((-1 : ℝ) ^ r * besselProjection (i : ℤ) (Int.negSucc r) t) *
    booLSite t (Int.negSucc r) (j : ℤ)

/-- The factorial-weighted kernel remaining after extracting the scalar factor
from a negative-site resolvent summand. -/
noncomputable def booPositiveLommelTerm (t : ℝ) (i j r : ℕ) : ℝ :=
  (t ^ r / (Nat.factorial r : ℝ)) *
      (besselJ i (2 * t) * besselJ r (2 * t) +
        besselJ (i + 1) (2 * t) * besselJ (r + 1) (2 * t)) /
    (((r : ℝ) + i + 1) * ((r : ℝ) + j + 1))

/-- Explicit negative-site summand in factored form. -/
lemma booNegativeResolventTerm_eq (t : ℝ) (i j r : ℕ) :
    booNegativeResolventTerm t i j r =
      -(t ^ (j + 2) / (Nat.factorial j : ℝ)) * booPositiveLommelTerm t i j r := by
  rw [booNegativeResolventTerm, besselProjection_ofNat_negSucc,
    booLSite_negSucc_ofNat, booPositiveLommelTerm]
  have hsign : (-1 : ℝ) ^ (r * 2) = 1 := by
    rw [show r * 2 = 2 * r by omega, pow_mul]
    norm_num
  simp only [pow_add, hsign]
  have hsign' : ((-1 : ℝ) ^ r) ^ 2 = 1 := by
    rw [← pow_mul]
    exact hsign
  field_simp
  rw [hsign']
  ring


/-- The positive-quadrant Lommel sum, normalized to the Bessel projection.
This is the computational heart of the off-diagonal resolvent identity. -/
theorem mul_tsum_booPositiveLommelTerm (i j : ℕ) (hij : i ≠ j)
    (t : ℝ) (ht : t ≠ 0) :
    (t ^ (j + 2) / (Nat.factorial j : ℝ)) *
        (∑' r : ℕ, booPositiveLommelTerm t i j r) = besselProjection (i : ℤ) (j : ℤ) t := by
  let A : ℕ → ℝ := fun r => lommelWeight (i + 1) t r * besselJ r (2 * t)
  let B : ℕ → ℝ := fun r => lommelWeight (j + 1) t r * besselJ r (2 * t)
  let C : ℕ → ℝ := fun r => lommelWeight (i + 1) t r * besselJ (r + 1) (2 * t)
  let D : ℕ → ℝ := fun r => lommelWeight (j + 1) t r * besselJ (r + 1) (2 * t)
  have hijR : (j : ℝ) - i ≠ 0 := by
    have h : (j : ℝ) ≠ i := by exact_mod_cast (Ne.symm hij)
    exact sub_ne_zero.mpr h
  have hA : HasSum A
      ((Nat.factorial i : ℝ) * besselJ (i + 1) (2 * t) / t ^ (i + 1)) := by
    simpa only [A, Nat.add_sub_cancel] using hasSum_lommelFirst (i + 1) (Nat.succ_pos i) t ht
  have hB : HasSum B
      ((Nat.factorial j : ℝ) * besselJ (j + 1) (2 * t) / t ^ (j + 1)) := by
    simpa only [B, Nat.add_sub_cancel] using hasSum_lommelFirst (j + 1) (Nat.succ_pos j) t ht
  have hC : HasSum C
      (1 / t - (Nat.factorial i : ℝ) * besselJ i (2 * t) / t ^ (i + 1)) := by
    simpa only [C, Nat.add_sub_cancel] using hasSum_lommelSecond (i + 1) (Nat.succ_pos i) t ht
  have hD : HasSum D
      (1 / t - (Nat.factorial j : ℝ) * besselJ j (2 * t) / t ^ (j + 1)) := by
    simpa only [D, Nat.add_sub_cancel] using hasSum_lommelSecond (j + 1) (Nat.succ_pos j) t ht
  have hsum : HasSum (fun r => (1 / ((j : ℝ) - i)) *
      (besselJ i (2 * t) * (A r - B r) + besselJ (i + 1) (2 * t) * (C r - D r)))
      ((1 / ((j : ℝ) - i)) *
        (besselJ i (2 * t) *
          ((Nat.factorial i : ℝ) * besselJ (i + 1) (2 * t) / t ^ (i + 1) -
            (Nat.factorial j : ℝ) * besselJ (j + 1) (2 * t) / t ^ (j + 1)) +
          besselJ (i + 1) (2 * t) *
            ((1 / t - (Nat.factorial i : ℝ) * besselJ i (2 * t) / t ^ (i + 1)) -
              (1 / t - (Nat.factorial j : ℝ) * besselJ j (2 * t) / t ^ (j + 1))))) :=
    (((hA.sub hB).mul_left (besselJ i (2 * t))).add
      ((hC.sub hD).mul_left (besselJ (i + 1) (2 * t)))).mul_left (1 / ((j : ℝ) - i))
  have hpoint (r : ℕ) : booPositiveLommelTerm t i j r =
      (1 / ((j : ℝ) - i)) *
        (besselJ i (2 * t) * (A r - B r) + besselJ (i + 1) (2 * t) * (C r - D r)) := by
    dsimp [booPositiveLommelTerm, A, B, C, D, lommelWeight]
    have hri : (r : ℝ) + i + 1 ≠ 0 := by positivity
    have hrj : (r : ℝ) + j + 1 ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  have htsum : (∑' r : ℕ, booPositiveLommelTerm t i j r) =
      (1 / ((j : ℝ) - i)) *
        (besselJ i (2 * t) *
          ((Nat.factorial i : ℝ) * besselJ (i + 1) (2 * t) / t ^ (i + 1) -
            (Nat.factorial j : ℝ) * besselJ (j + 1) (2 * t) / t ^ (j + 1)) +
          besselJ (i + 1) (2 * t) *
            ((1 / t - (Nat.factorial i : ℝ) * besselJ i (2 * t) / t ^ (i + 1)) -
              (1 / t - (Nat.factorial j : ℝ) * besselJ j (2 * t) / t ^ (j + 1)))) := by
    rw [tsum_congr hpoint]
    exact hsum.tsum_eq
  rw [htsum, besselProjection_eq_offDiag (by exact_mod_cast hij : (i : ℤ) ≠ (j : ℤ))]
  simp only [besselJZ_natCast', besselJZ_natCast_add_one', besselJZ_one_add_natCast',
    Nat.add_comm]
  have hjiR : (i : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
  field_simp [ht, hijR, hjiR]
  push_cast
  ring

/-- **Off-diagonal positive-quadrant BOO resolvent identity.**  The sum of the
Bessel projection and the negative-site `K L` term vanishes. -/
theorem besselProjection_add_tsum_booNegativeResolventTerm
    (i j : ℕ) (hij : i ≠ j) (t : ℝ) (ht : t ≠ 0) :
    besselProjection (i : ℤ) (j : ℤ) t +
        (∑' r : ℕ, booNegativeResolventTerm t i j r) = 0 := by
  simp_rw [booNegativeResolventTerm_eq]
  rw [tsum_mul_left]
  have h := mul_tsum_booPositiveLommelTerm i j hij t ht
  rw [← h]
  ring


/-- BOO's diagonal sign on integer sites (the half-integer shift is suppressed). -/
noncomputable def booEpsilon (i : ℤ) : ℝ :=
  if 0 ≤ i then 1 else (-1 : ℝ) ^ (i + 1).natAbs

@[simp] lemma booEpsilon_ofNat (i : ℕ) : booEpsilon (i : ℤ) = 1 := by
  simp [booEpsilon]

@[simp] lemma booEpsilon_negSucc (r : ℕ) :
    booEpsilon (Int.negSucc r) = (-1 : ℝ) ^ r := by
  have hrN : ¬ 0 ≤ Int.negSucc r := not_le_of_gt (Int.negSucc_lt_zero r)
  have hshift : Int.negSucc r + 1 = -(r : ℤ) := by
    simp only [Int.negSucc_eq]
    push_cast
    ring
  simp [booEpsilon, hrN, hshift]

/-- The BOO correlation kernel on integer sites.  Off the diagonal this is
`sgn(i) ε_i ε_j P_t(i,j)`; the negative diagonal is complemented. -/
noncomputable def booCorrelationSite (t : ℝ) (i j : ℤ) : ℝ :=
  if i = j then
    if 0 ≤ i then besselProjection i j t else 1 - besselProjection i j t
  else
    (if 0 ≤ i then 1 else -1) * booEpsilon i * booEpsilon j * besselProjection i j t

lemma booCorrelationSite_ofNat_ofNat_of_ne {i j : ℕ} (hij : i ≠ j) (t : ℝ) :
    booCorrelationSite t (i : ℤ) (j : ℤ) = besselProjection (i : ℤ) (j : ℤ) t := by
  have hne : (i : ℤ) ≠ (j : ℤ) := by exact_mod_cast hij
  simp [booCorrelationSite, hne]

lemma booCorrelationSite_ofNat_negSucc (i r : ℕ) (t : ℝ) :
    booCorrelationSite t (i : ℤ) (Int.negSucc r) =
      (-1 : ℝ) ^ r * besselProjection (i : ℤ) (Int.negSucc r) t := by
  have hne : (i : ℤ) ≠ Int.negSucc r := by omega
  simp [booCorrelationSite, hne]

lemma booLSite_eq_zero_of_nonneg_ofNat {k : ℤ} (hk : 0 ≤ k) (j : ℕ) (t : ℝ) :
    booLSite t k (j : ℤ) = 0 := by
  have hj : ¬ (j : ℤ) < 0 := not_lt_of_ge (Int.natCast_nonneg j)
  simp [booLSite, hk, hj]

/-- **Genuine off-diagonal BOO resolvent equation on the positive quadrant.**
The `tsum` is the full bilateral `(K L)(i,j)` product; all other summands
vanish, and the negative ones are evaluated by Lommel. -/
theorem booCorrelation_add_mul_booL_sub_booL_ofNat_ofNat_of_ne
    {i j : ℕ} (hij : i ≠ j) (t : ℝ) (ht : t ≠ 0) :
    booCorrelationSite t (i : ℤ) (j : ℤ) +
        (∑' k : ℤ, booCorrelationSite t (i : ℤ) k * booLSite t k (j : ℤ)) -
        booLSite t (i : ℤ) (j : ℤ) = 0 := by
  rw [booLSite_eq_zero_of_nonneg_ofNat (Int.natCast_nonneg i) j, sub_zero,
    booCorrelationSite_ofNat_ofNat_of_ne hij]
  have hsupport : Function.support
      (fun k : ℤ => booCorrelationSite t (i : ℤ) k * booLSite t k (j : ℤ)) ⊆
      Set.range Int.negSucc := by
    intro k hk
    have hkneg : k < 0 := by
      by_contra! hk0
      apply hk
      change booCorrelationSite t (i : ℤ) k * booLSite t k (j : ℤ) = 0
      rw [booLSite_eq_zero_of_nonneg_ofNat hk0 j]
      simp
    obtain ⟨r, rfl⟩ := Int.eq_negSucc_of_lt_zero hkneg
    exact ⟨r, rfl⟩
  have hinj : Function.Injective Int.negSucc := by
    intro a b hab
    exact Int.negSucc.inj hab
  have hreindex := Function.Injective.tsum_eq hinj hsupport
  rw [← hreindex]
  have hterm (r : ℕ) :
      booCorrelationSite t (i : ℤ) (Int.negSucc r) * booLSite t (Int.negSucc r) (j : ℤ) =
        booNegativeResolventTerm t i j r := by
    rw [booCorrelationSite_ofNat_negSucc, booNegativeResolventTerm]
  simp_rw [hterm]
  exact besselProjection_add_tsum_booNegativeResolventTerm i j hij t ht


/-- Reflection symmetry of the off-diagonal Bessel projection on two negative
sites, with the sign expressed using the reflected nonnegative orders. -/
lemma besselProjection_negSucc_negSucc_of_ne {a b : ℕ} (hab : a ≠ b) (t : ℝ) :
    besselProjection (Int.negSucc a) (Int.negSucc b) t =
      -((-1 : ℝ) ^ a * (-1 : ℝ) ^ b) * besselProjection (a : ℤ) (b : ℤ) t := by
  have hne₁ : Int.negSucc a ≠ Int.negSucc b := by
    intro h
    exact hab (Int.negSucc.inj h)
  have hne₂ : (a : ℤ) ≠ (b : ℤ) := by exact_mod_cast hab
  rw [besselProjection_eq_offDiag hne₁, besselProjection_eq_offDiag hne₂]
  have ha : Int.negSucc a + 1 = -(a : ℤ) := by
    simp only [Int.negSucc_eq]
    push_cast
    ring
  have hb : Int.negSucc b + 1 = -(b : ℤ) := by
    simp only [Int.negSucc_eq]
    push_cast
    ring
  rw [ha, hb, besselJZ_neg_natCast, besselJZ_neg_natCast]
  have hden : (Int.negSucc a : ℝ) - (Int.negSucc b : ℝ) = -((a : ℝ) - b) := by
    simp only [Int.cast_negSucc]
    push_cast
    ring
  rw [hden]
  simp only [div_eq_mul_inv, inv_neg]
  simp only [besselJZ_negSucc, besselJZ_natCast', besselJZ_natCast_add_one',
    besselJZ_one_add_natCast', Int.cast_negSucc, Int.cast_natCast]
  push_cast
  simp only [pow_succ]
  ring

lemma booCorrelationSite_negSucc_ofNat (a k : ℕ) (t : ℝ) :
    booCorrelationSite t (Int.negSucc a) (k : ℤ) =
      -(-1 : ℝ) ^ a * besselProjection (Int.negSucc a) (k : ℤ) t := by
  have hne : Int.negSucc a ≠ (k : ℤ) := by omega
  simp [booCorrelationSite, hne]

lemma besselProjection_negSucc_ofNat (a k : ℕ) (t : ℝ) :
    besselProjection (Int.negSucc a) (k : ℤ) t =
      t * ((-1 : ℝ) ^ a *
        (besselJ k (2 * t) * besselJ a (2 * t) +
          besselJ (k + 1) (2 * t) * besselJ (a + 1) (2 * t))) /
        ((k : ℝ) + a + 1) := by
  rw [besselProjection_comm, besselProjection_ofNat_negSucc]

/-- The reflected negative-site summand is exactly the nonnegative-site
summand in the negative-quadrant resolvent. -/
lemma booNegativeResolventTerm_reflection (a b k : ℕ) (t : ℝ) :
    booNegativeResolventTerm t a b k =
      booCorrelationSite t (Int.negSucc a) (k : ℤ) *
        booLSite t (k : ℤ) (Int.negSucc b) := by
  rw [booNegativeResolventTerm, booCorrelationSite_negSucc_ofNat,
    besselProjection_ofNat_negSucc,
    besselProjection_negSucc_ofNat, booLSite_negSucc_ofNat,
    booLSite_skew t (k : ℤ) (Int.negSucc b), booLSite_negSucc_ofNat]
  have hsignk : (-1 : ℝ) ^ (k * 2) = 1 := by
    rw [show k * 2 = 2 * k by omega, pow_mul]
    norm_num
  have hsigna : (-1 : ℝ) ^ (a * 2) = 1 := by
    rw [show a * 2 = 2 * a by omega, pow_mul]
    norm_num
  simp only [pow_add]
  field_simp
  ring_nf
  rw [hsignk, hsigna]

/-- Off-diagonal BOO correlation is invariant under reflecting both negative
sites to their nonnegative partners. -/
lemma booCorrelationSite_reflection_negSucc_negSucc_of_ne
    {a b : ℕ} (hab : a ≠ b) (t : ℝ) :
    booCorrelationSite t (a : ℤ) (b : ℤ) =
      booCorrelationSite t (Int.negSucc a) (Int.negSucc b) := by
  rw [booCorrelationSite_ofNat_ofNat_of_ne hab]
  have hne : Int.negSucc a ≠ Int.negSucc b := by
    intro h
    exact hab (Int.negSucc.inj h)
  simp only [booCorrelationSite, hne, if_neg, Int.negSucc_lt_zero, not_le_of_gt,
    booEpsilon_negSucc, if_false]
  rw [besselProjection_negSucc_negSucc_of_ne hab]
  have hsigna : (-1 : ℝ) ^ (a * 2) = 1 := by
    rw [show a * 2 = 2 * a by omega, pow_mul]
    norm_num
  have hsignb : (-1 : ℝ) ^ (b * 2) = 1 := by
    rw [show b * 2 = 2 * b by omega, pow_mul]
    norm_num
  ring_nf
  rw [hsigna, hsignb]
  ring

lemma booLSite_negSucc_negSucc (a b : ℕ) (t : ℝ) :
    booLSite t (Int.negSucc a) (Int.negSucc b) = 0 := by
  have ha : Int.negSucc a < 0 := Int.negSucc_lt_zero a
  have hb : ¬ 0 ≤ Int.negSucc b := not_le_of_gt (Int.negSucc_lt_zero b)
  simp [booLSite, not_le_of_gt ha, hb]

/-- **Off-diagonal BOO resolvent equation on the negative quadrant**, obtained
by reflecting the proved positive-quadrant Lommel identity. -/
theorem booCorrelation_add_mul_booL_sub_booL_negSucc_negSucc_of_ne
    {a b : ℕ} (hab : a ≠ b) (t : ℝ) (ht : t ≠ 0) :
    booCorrelationSite t (Int.negSucc a) (Int.negSucc b) +
        (∑' k : ℤ, booCorrelationSite t (Int.negSucc a) k * booLSite t k (Int.negSucc b)) -
        booLSite t (Int.negSucc a) (Int.negSucc b) = 0 := by
  rw [booLSite_negSucc_negSucc, sub_zero,
    ← booCorrelationSite_reflection_negSucc_negSucc_of_ne hab]
  have hsupport : Function.support
      (fun k : ℤ => booCorrelationSite t (Int.negSucc a) k * booLSite t k (Int.negSucc b)) ⊆
      Set.range Int.ofNat := by
    intro k hk
    cases k with
    | ofNat k => exact ⟨k, rfl⟩
    | negSucc k =>
      exfalso
      apply hk
      change booCorrelationSite t (Int.negSucc a) (Int.negSucc k) *
        booLSite t (Int.negSucc k) (Int.negSucc b) = 0
      rw [booLSite_negSucc_negSucc]
      simp
  have hreindex := Function.Injective.tsum_eq Int.ofNat_injective hsupport
  rw [← hreindex]
  rw [booCorrelationSite_ofNat_ofNat_of_ne hab]
  have hpos := besselProjection_add_tsum_booNegativeResolventTerm a b hab t ht
  convert hpos using 1
  congr 1
  apply tsum_congr
  intro k
  exact (booNegativeResolventTerm_reflection a b k t).symm


lemma besselProjection_zero (i j : ℤ) :
    besselProjection i j 0 = if i = j ∧ i < 0 then 1 else 0 := by
  calc
    besselProjection i j 0 = besselProjectionX i j (2 * 0) :=
      (besselProjectionX_eq i j 0).symm
    _ = besselProjectionX i j 0 := by norm_num
    _ = if i = j ∧ i < 0 then 1 else 0 := besselProjectionX_zero i j

lemma booLSite_zero (i j : ℤ) : booLSite 0 i j = 0 := by
  by_cases hi : 0 ≤ i
  · by_cases hj : j < 0
    · have hpos : 0 < (i - j).toNat := by omega
      simp [booLSite, hi, hj, zero_pow hpos.ne']
    · simp [booLSite, hi, hj]
  · by_cases hj : 0 ≤ j
    · have hpos : 0 < (j - i).toNat := by omega
      simp [booLSite, hi, hj, zero_pow hpos.ne']
    · simp [booLSite, hi, hj]

lemma booCorrelationSite_zero (i j : ℤ) : booCorrelationSite 0 i j = 0 := by
  by_cases hij : i = j
  · subst j
    by_cases hi : 0 ≤ i
    · simp [booCorrelationSite, hi, besselProjection_zero]
    · have hiN : i < 0 := lt_of_not_ge hi
      simp [booCorrelationSite, hi, hiN, besselProjection_zero]
  · simp [booCorrelationSite, hij, besselProjection_zero]

/-- The full resolvent equation at the vacuum parameter, useful as the initial
condition for any subsequent analytic continuation argument. -/
theorem booCorrelation_add_mul_booL_sub_booL_zero (i j : ℤ) :
    booCorrelationSite 0 i j +
        (∑' k : ℤ, booCorrelationSite 0 i k * booLSite 0 k j) - booLSite 0 i j = 0 := by
  simp [booCorrelationSite_zero, booLSite_zero]

end LargestTypicalDegrees
