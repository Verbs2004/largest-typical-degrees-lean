/-
The actual lag-correlation Fourier identity, proved by entrywise commutator
energy and explicit absolutely summable diagonal rearrangements.
-/
import BesselLagFourierQuadrant

open scoped BigOperators Topology Nat Real Complex lp ENNReal
open Filter MeasureTheory

namespace LargestTypicalDegrees

lemma norm_exp_int_sub_one_sq (z : ℤ) (u : ℝ) :
    ‖Complex.exp ((z : ℂ) * (u : ℂ) * Complex.I) - 1‖ ^ 2 =
      2 * (1 - Real.cos ((z : ℝ) * u)) := by
  rw [show (z : ℂ) * (u : ℂ) * Complex.I =
    ((((z : ℝ) * u : ℝ)) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  nlinarith [Real.sin_sq_add_cos_sq ((z : ℝ) * u)]

lemma norm_phase_sub_phase_sq (i j : ℤ) (u : ℝ) :
    ‖Complex.exp ((j : ℂ) * (u : ℂ) * Complex.I) -
      Complex.exp ((i : ℂ) * (u : ℂ) * Complex.I)‖ ^ 2 =
        2 * (1 - Real.cos (((j - i : ℤ) : ℝ) * u)) := by
  have hji : (j : ℂ) * (u : ℂ) * Complex.I =
      (i : ℂ) * (u : ℂ) * Complex.I + ((j - i : ℤ) : ℂ) * (u : ℂ) * Complex.I := by
    push_cast
    ring
  have hfactor : Complex.exp ((j : ℂ) * (u : ℂ) * Complex.I) -
      Complex.exp ((i : ℂ) * (u : ℂ) * Complex.I) =
      Complex.exp ((i : ℂ) * (u : ℂ) * Complex.I) *
        (Complex.exp (((j - i : ℤ) : ℂ) * (u : ℂ) * Complex.I) - 1) := by
    rw [hji, Complex.exp_add]
    ring
  rw [hfactor, norm_mul, norm_exp_int_mul_ofReal_mul_I, one_mul,
    norm_exp_int_sub_one_sq]

lemma besselCommutator_norm_sq (t u : ℝ) (p : ℤ × ℤ) :
    ‖besselCommutator t u (lpCoord p.2) p.1‖ ^ 2 =
      2 * (1 - Real.cos (((p.2 - p.1 : ℤ) : ℝ) * u)) *
        besselProjection p.1 p.2 t ^ 2 := by
  rw [besselCommutator_coord, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, norm_phase_sub_phase_sq]
  ring

/-- Shear from lag coordinates `(i,h)` to matrix coordinates `(i,i+h)`. -/
def besselLagShear : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- The original commutator energy in lag coordinates. -/
noncomputable def besselLagEnergy (t u : ℝ) : ℤ × ℤ → ℝ := fun p =>
  2 * (1 - Real.cos ((p.2 : ℝ) * u)) * besselProjection (p.1 + p.2) p.1 t ^ 2

lemma besselCommutator_norm_sq_shear (t u : ℝ) (p : ℤ × ℤ) :
    ‖besselCommutator t u (lpCoord (besselLagShear p).2) (besselLagShear p).1‖ ^ 2 =
      besselLagEnergy t u p := by
  rw [besselCommutator_norm_sq]
  simp only [besselLagShear, Equiv.coe_fn_mk, besselLagEnergy]
  rw [show p.1 + p.2 - p.1 = p.2 by ring]
  rw [besselProjection_comm]

lemma summable_besselCommutator_norm_sq (t u : ℝ) :
    Summable (fun p : ℤ × ℤ => ‖besselCommutator t u (lpCoord p.2) p.1‖ ^ 2) := by
  exact (summable_entrySq_of_unitary_conjugate
    (besselCommutator t u) (besselConjugatedCommutator t u)
    (besselShiftIsometry (2 * t)) (besselShiftIsometry (-2 * t))
    (besselConjugatedCommutator_eq t u)
    (summable_besselConjugatedCommutator_norm_sq t u)).1

lemma tsum_besselCommutator_norm_sq (t u : ℝ) :
    (∑' p : ℤ × ℤ, ‖besselCommutator t u (lpCoord p.2) p.1‖ ^ 2) =
      2 * besselT0 (PoissonMean.poissonArgument t u) := by
  calc
    _ = ∑' p : ℤ × ℤ, ‖besselConjugatedCommutator t u (lpCoord p.2) p.1‖ ^ 2 :=
      (summable_entrySq_of_unitary_conjugate
        (besselCommutator t u) (besselConjugatedCommutator t u)
        (besselShiftIsometry (2 * t)) (besselShiftIsometry (-2 * t))
        (besselConjugatedCommutator_eq t u)
        (summable_besselConjugatedCommutator_norm_sq t u)).2
    _ = _ := tsum_besselConjugatedCommutator_norm_sq t u

lemma summable_besselLagEnergy (t u : ℝ) : Summable (besselLagEnergy t u) := by
  have h := (besselLagShear.summable_iff).2 (summable_besselCommutator_norm_sq t u)
  apply h.congr
  intro p
  exact besselCommutator_norm_sq_shear t u p

lemma tsum_besselLagEnergy_eq_commutator (t u : ℝ) :
    (∑' p, besselLagEnergy t u p) =
      ∑' p : ℤ × ℤ, ‖besselCommutator t u (lpCoord p.2) p.1‖ ^ 2 := by
  calc
    _ = ∑' p : ℤ × ℤ,
        ‖besselCommutator t u (lpCoord (besselLagShear p).2) (besselLagShear p).1‖ ^ 2 :=
      tsum_congr (fun p => (besselCommutator_norm_sq_shear t u p).symm)
    _ = _ := besselLagShear.tsum_eq
      (fun p : ℤ × ℤ => ‖besselCommutator t u (lpCoord p.2) p.1‖ ^ 2)

/-- The scalar coefficient on each integer lag diagonal. -/
noncomputable def besselLagFunction (t u : ℝ) (h : ℤ) : ℝ :=
  2 * (1 - Real.cos ((h : ℝ) * u)) * besselLagCorrelation t h

lemma tsum_i_besselLagEnergy (t u : ℝ) (h : ℤ) :
    (∑' i : ℤ, besselLagEnergy t u (i, h)) = besselLagFunction t u h := by
  unfold besselLagEnergy besselLagFunction besselLagCorrelation
  change (∑' i : ℤ, 2 * (1 - Real.cos ((h : ℝ) * u)) *
    besselProjection (i + h) i t ^ 2) = _
  rw [tsum_mul_left]

lemma summable_besselLagFunction (t u : ℝ) : Summable (besselLagFunction t u) := by
  have h := (summable_besselLagEnergy t u).prod_symm.prod
  apply h.congr
  intro h
  simpa only [Prod.swap_prod_mk] using tsum_i_besselLagEnergy t u h

lemma tsum_besselLagEnergy (t u : ℝ) :
    (∑' p, besselLagEnergy t u p) = ∑' h : ℤ, besselLagFunction t u h := by
  calc
    _ = ∑' i : ℤ, ∑' h : ℤ, besselLagEnergy t u (i, h) :=
      (summable_besselLagEnergy t u).tsum_prod
    _ = ∑' h : ℤ, ∑' i : ℤ, besselLagEnergy t u (i, h) :=
      (Summable.tsum_comm (f := fun i h => besselLagEnergy t u (i, h))
        (summable_besselLagEnergy t u)).symm
    _ = _ := tsum_congr (tsum_i_besselLagEnergy t u)

lemma besselLagCorrelation_neg (t : ℝ) (h : ℤ) :
    besselLagCorrelation t (-h) = besselLagCorrelation t h := by
  unfold besselLagCorrelation
  rw [← (Equiv.addRight h).tsum_eq
    (fun i : ℤ => besselProjection (i + -h) i t ^ 2)]
  apply tsum_congr
  intro i
  simp only [Equiv.coe_addRight]
  rw [show i + h + -h = i by ring]
  rw [besselProjection_comm]

lemma besselLagFunction_even (t u : ℝ) : Function.Even (besselLagFunction t u) := by
  intro h
  simp only [besselLagFunction, Int.cast_neg, neg_mul, Real.cos_neg,
    besselLagCorrelation_neg]

lemma tsum_besselLagFunction (t u : ℝ) :
    (∑' h : ℤ, besselLagFunction t u h) =
      4 * (∑' h : ℕ, (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) *
        besselLagCorrelation t ((h + 1 : ℕ) : ℤ)) := by
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat
    (besselLagFunction_even t u) (summable_besselLagFunction t u)]
  have hzero : besselLagFunction t u 0 = 0 := by simp [besselLagFunction]
  rw [hzero, zero_add]
  rw [show (∑' n : ℕ+, besselLagFunction t u (n : ℤ)) =
      ∑' h : ℕ, besselLagFunction t u (((h + 1 : ℕ) : ℤ)) from
      (tsum_pnat_eq_tsum_succ
        (f := fun n : ℕ => besselLagFunction t u (n : ℤ)))]
  simp only [besselLagFunction, Int.cast_natCast]
  have hpos : (∑' h : ℕ, 2 * (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) *
      besselLagCorrelation t ((h + 1 : ℕ) : ℤ)) =
      2 * (∑' h : ℕ, (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) *
        besselLagCorrelation t ((h + 1 : ℕ) : ℤ)) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro h
    ring
  rw [hpos]
  norm_num [two_smul]
  ring

/-- The signed-argument form of the actual lag-correlation Fourier identity. -/
theorem two_mul_tsum_one_sub_cos_mul_besselLagCorrelation_eq (t u : ℝ) :
    2 * (∑' h : ℕ, (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) *
      besselLagCorrelation t ((h + 1 : ℕ) : ℤ)) =
        besselT0 (PoissonMean.poissonArgument t u) := by
  have hmain : 4 * (∑' h : ℕ, (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) *
      besselLagCorrelation t ((h + 1 : ℕ) : ℤ)) =
        2 * besselT0 (PoissonMean.poissonArgument t u) := by
    calc
      _ = ∑' h : ℤ, besselLagFunction t u h := (tsum_besselLagFunction t u).symm
      _ = ∑' p, besselLagEnergy t u p := (tsum_besselLagEnergy t u).symm
      _ = ∑' p : ℤ × ℤ, ‖besselCommutator t u (lpCoord p.2) p.1‖ ^ 2 :=
        tsum_besselLagEnergy_eq_commutator t u
      _ = _ := tsum_besselCommutator_norm_sq t u
  linarith

lemma besselT0_neg (a : ℝ) : besselT0 (-a) = besselT0 a := by
  rw [← besselT0_eq_weighted_sum, ← besselT0_eq_weighted_sum]
  apply tsum_congr
  intro k
  rw [besselJ_neg]
  simp only [mul_pow]
  rw [← pow_mul]
  simp [mul_comm]

lemma besselT0_abs (a : ℝ) : besselT0 |a| = besselT0 a := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
  · rw [abs_of_nonpos ha]
    exact besselT0_neg a

/-- **The actual unconditional lag-correlation Fourier identity.** -/
theorem two_mul_tsum_one_sub_cos_mul_besselLagCorrelation (t u : ℝ) :
    2 * (∑' h : ℕ, (1 - Real.cos (((h + 1 : ℕ) : ℝ) * u)) *
      besselLagCorrelation t ((h + 1 : ℕ) : ℤ)) =
        besselT0 |PoissonMean.poissonArgument t u| := by
  rw [besselT0_abs]
  exact two_mul_tsum_one_sub_cos_mul_besselLagCorrelation_eq t u

/-- The Fourier and logarithmic inputs are now both unconditional. -/
theorem besselCorrelationFourierInput (t : ℝ) : BesselCorrelationFourierInput t where
  fourier := two_mul_tsum_one_sub_cos_mul_besselLagCorrelation t
  summable_log := summable_besselLagCorrelation_mul_log t

end LargestTypicalDegrees
