import ReferenceSums

open scoped BigOperators Topology
open Finset Filter intervalIntegral MeasureTheory

namespace LargestTypicalDegrees

/-- Logarithmic error in the Stirling sequence relative to its limit. -/
noncomputable def stirlingLogError (d : ℕ) : ℝ :=
  Real.log (Stirling.stirlingSeq d) - Real.log (Real.sqrt Real.pi)

theorem stirlingLogError_nonneg {d : ℕ} (hd : 0 < d) : 0 ≤ stirlingLogError d := by
  unfold stirlingLogError
  have h := Real.log_le_log (by positivity : (0 : ℝ) < Real.sqrt Real.pi)
    (Stirling.sqrt_pi_le_stirlingSeq (Nat.ne_of_gt hd))
  linarith

/-- Robbins' successive-difference bound telescopes to an explicit `1/d`
error estimate for the logarithmic Stirling sequence. -/
theorem stirlingLogError_le {d : ℕ} (hd : 0 < d) :
    stirlingLogError d ≤ 1 / (12 * (d : ℝ)) := by
  let L : ℕ → ℝ := fun n => Real.log (Stirling.stirlingSeq n)
  have hlim : Tendsto (fun m => L (m + d)) atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    have h := Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity : Real.sqrt Real.pi ≠ 0)
    exact h.comp (tendsto_add_atTop_nat d)
  have hbound (m : ℕ) : L d - L (m + d) ≤ 1 / (12 * (d : ℝ)) := by
    calc
      L d - L (m + d) = ∑ j ∈ range m, (L (j + d) - L (j + 1 + d)) := by
        simpa using (Finset.sum_range_sub' (fun j => L (j + d)) m).symm
      _ ≤ ∑ j ∈ range m, (1 / 12 : ℝ) *
          (1 / ((j + d : ℕ) : ℝ) - 1 / ((j + 1 + d : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hRobbins := Stirling.log_stirlingSeq_sdiff_le (j + d)
        have hpos : (0 : ℝ) < ((j + d : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < j + d by omega)
        have heq : 1 / (12 * ((j + d : ℕ) : ℝ) * (((j + d : ℕ) : ℝ) + 1)) =
            (1 / 12 : ℝ) * (1 / ((j + d : ℕ) : ℝ) - 1 / ((j + 1 + d : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        dsimp [L]
        rw [← heq]
        simpa [add_assoc, add_comm, add_left_comm] using hRobbins
      _ = (1 / 12 : ℝ) * (1 / (d : ℝ) - 1 / ((m + d : ℕ) : ℝ)) := by
        rw [← Finset.mul_sum]
        congr 1
        simpa using Finset.sum_range_sub'
          (fun j => (1 / ((j + d : ℕ) : ℝ))) m
      _ ≤ 1 / (12 * (d : ℝ)) := by
        have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        have hmd0 : (0 : ℝ) ≤ 1 / ((m + d : ℕ) : ℝ) := by positivity
        field_simp
        nlinarith
  have hlim' : Tendsto (fun m => L d - L (m + d)) atTop
      (𝓝 (L d - Real.log (Real.sqrt Real.pi))) := tendsto_const_nhds.sub hlim
  exact le_of_tendsto' hlim' hbound

/-- The factorial logarithm differs from its leading Stirling expansion by
exactly `stirlingLogError`. -/
theorem log_factorial_eq_main_add_stirlingLogError {d : ℕ} (hd : 0 < d) :
    Real.log (d.factorial : ℝ) =
      ((d : ℝ) + 1 / 2) * Real.log d - d + Real.log (2 * Real.pi) / 2 +
        stirlingLogError d := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hformula := Stirling.log_stirlingSeq_formula d
  have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero]
  have hlog2d : Real.log (2 * (d : ℝ)) = Real.log 2 + Real.log d := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hd0]
  have hlogde : Real.log ((d : ℝ) / Real.exp 1) = Real.log d - 1 := by
    rw [Real.log_div hd0 (Real.exp_ne_zero 1), Real.log_exp]
  have hlogsqrt : Real.log (Real.sqrt Real.pi) = Real.log Real.pi / 2 := by
    rw [Real.log_sqrt Real.pi_pos.le]
  rw [hlog2d, hlogde] at hformula
  rw [hlog2pi]
  unfold stirlingLogError
  rw [hlogsqrt]
  linarith


/-- Weighted logarithmic sum, stopping at `d-1` as in the paper. -/
noncomputable def weightedLogSum (d : ℕ) : ℝ :=
  ∑ h ∈ Icc 1 (d - 1), (h : ℝ) * Real.log (h : ℝ)

/-- The exact integral of `x log x` on `[1,d]`. -/
theorem integral_mul_log_one_to {d : ℝ} (hd : 1 ≤ d) :
    (∫ x in (1 : ℝ)..d, x * Real.log x) =
      d ^ 2 * Real.log d / 2 - d ^ 2 / 4 + 1 / 4 := by
  let F : ℝ → ℝ := fun x => x ^ 2 * Real.log x / 2 - x ^ 2 / 4
  have hderiv (x : ℝ) (hx : x ∈ Set.uIcc (1 : ℝ) d) : HasDerivAt F (x * Real.log x) x := by
    have hxne : x ≠ 0 := by
      rw [Set.uIcc_of_le hd] at hx
      linarith [hx.1]
    have h1 := ((hasDerivAt_pow 2 x).div_const 2).mul ((hasDerivAt_id x).log hxne)
    have h2 := (hasDerivAt_pow 2 x).div_const 4
    have hfun : F = ((fun x => x ^ 2 / 2) * fun y => Real.log (id y)) -
        (fun x => x ^ 2 / 4) := by
      funext y
      change y ^ 2 * Real.log y / 2 - y ^ 2 / 4 =
        (y ^ 2 / 2) * Real.log y - y ^ 2 / 4
      ring
    rw [hfun]
    have hscalar : (↑2 * x ^ (2 - 1) / 2 * Real.log (id x) +
          x ^ 2 / 2 * (1 / id x)) - ↑2 * x ^ (2 - 1) / 4 = x * Real.log x := by
      simp only [id_eq, Nat.reduceSub, pow_one]
      field_simp [hxne]
      ring
    rw [← hscalar]
    exact h1.sub h2
  have hint : IntervalIntegrable (fun x : ℝ => x * Real.log x) volume 1 d :=
    Real.continuous_mul_log.intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  dsimp [F] at h
  rw [h]
  norm_num

/-- On an interval with `d-1` unit cells, the trapezoidal rule is the
weighted logarithm sum plus half of the final endpoint term. -/
theorem trapezoidal_integral_eq_weightedLogSum {d : ℕ} (hd : 2 ≤ d) :
    trapezoidal_integral (fun x : ℝ => x * Real.log x) (d - 1) 1 d =
      weightedLogSum d + (d : ℝ) * Real.log d / 2 := by
  have hdpos : 0 < d - 1 := by omega
  have hN : ((d - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hdpos)
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  have hfactor : ((d : ℝ) - 1) / ((d - 1 : ℕ) : ℝ) = 1 := by
    rw [← hcast]
    exact div_self hN
  have harg (k : ℕ) : (1 : ℝ) + (k + 1) * ((d : ℝ) - 1) / ((d - 1 : ℕ) : ℝ) =
      ((k + 2 : ℕ) : ℝ) := by
    rw [mul_div_assoc, hfactor]
    push_cast
    ring
  have hset : Icc 1 (d - 1) = insert 1 (Icc 2 (d - 1)) := by
    ext h
    simp only [mem_Icc, mem_insert]
    omega
  have hsum : (∑ k ∈ range (d - 1 - 1),
      (fun x : ℝ => x * Real.log x)
        (1 + (k + 1) * ((d : ℝ) - 1) / ((d - 1 : ℕ) : ℝ))) = weightedLogSum d := by
    simp_rw [harg]
    unfold weightedLogSum
    rw [hset, sum_insert (by simp)]
    have hone : ((1 : ℕ) : ℝ) * Real.log ((1 : ℕ) : ℝ) = 0 := by norm_num
    rw [hone, zero_add]
    apply Finset.sum_bij (fun k _ => k + 2)
    · intro k hk
      simp only [mem_range] at hk
      simp only [mem_Icc]
      omega
    · intro a ha b hb hab
      omega
    · intro h hh
      simp only [mem_Icc] at hh
      refine ⟨h - 2, ?_, ?_⟩
      · simp only [mem_range]
        omega
      · omega
    · intro k hk
      rfl
  unfold trapezoidal_integral
  rw [hfactor, one_mul, hsum]
  norm_num
  ring


theorem weightedLogSum_eq_main_add_trapezoidal_error {d : ℕ} (hd : 2 ≤ d) :
    weightedLogSum d =
      (d : ℝ) ^ 2 * Real.log d / 2 - (d : ℝ) ^ 2 / 4 + 1 / 4 -
        (d : ℝ) * Real.log d / 2 +
          trapezoidal_error (fun x : ℝ => x * Real.log x) (d - 1) 1 d := by
  have htrap := trapezoidal_integral_eq_weightedLogSum hd
  have hint := integral_mul_log_one_to (d := (d : ℝ)) (by exact_mod_cast (by omega : 1 ≤ d))
  unfold trapezoidal_error
  rw [htrap, hint]
  ring

/-- Error on one unit cell for the trapezoidal approximation of `x log x`. -/
theorem abs_trapezoidal_error_mul_log_unit (k : ℕ) :
    |trapezoidal_error (fun x : ℝ => x * Real.log x) 1
      ((k : ℝ) + 1) ((k : ℝ) + 2)| ≤ 1 / (12 * ((k : ℝ) + 1)) := by
  let f : ℝ → ℝ := fun x => x * Real.log x
  let a : ℝ := (k : ℝ) + 1
  let b : ℝ := (k : ℝ) + 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a, b]; linarith
  have hsubIcc : Set.Icc a b ⊆ {0}ᶜ := by
    intro x hx
    simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
    linarith [hx.1]
  have hsub : Set.uIcc a b ⊆ {0}ᶜ := by
    simpa [Set.uIcc_of_le hab.le] using hsubIcc
  have hc : ContDiffOn ℝ 2 f (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab.le]
    exact contDiffOn_id.mul (Real.contDiffOn_log.mono hsubIcc)
  have hb : ∀ x, |iteratedDerivWithin 2 f (Set.uIcc a b) x| ≤ 1 / a := by
    intro x
    by_cases hx : x ∈ Set.uIcc a b
    · have hxne : x ≠ 0 := hsub hx
      have hcAt : ContDiffAt ℝ 2 f x :=
        contDiff_id.contDiffAt.mul (Real.contDiffAt_log.2 hxne)
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hab.ne) hcAt hx,
        iteratedDeriv_eq_iterate, Real.deriv2_mul_log]
      have hxa : a ≤ x := by
        rw [Set.uIcc_of_le hab.le] at hx
        exact hx.1
      have hxpos : 0 < x := ha.trans_le hxa
      rw [abs_inv, abs_of_pos hxpos]
      simpa only [one_div] using one_div_le_one_div_of_le ha hxa
    · have hclosed : IsClosed (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab.le]
        exact isClosed_Icc
      have hxc : x ∉ closure (Set.uIcc a b) := by
        rwa [hclosed.closure_eq]
      rw [show 2 = 1 + 1 by norm_num, iteratedDerivWithin_succ,
        derivWithin_zero_of_notMem_closure hxc]
      simp only [abs_zero]
      positivity
  have he := trapezoidal_error_le_of_c2 hc hb (N := 1) (by norm_num)
  dsimp [f, a, b] at he
  convert he using 1
  norm_num
  ring


/-- The summed trapezoidal error is logarithmic in `d`. -/
theorem abs_trapezoidal_error_mul_log {d : ℕ} (hd : 2 ≤ d) :
    |trapezoidal_error (fun x : ℝ => x * Real.log x) (d - 1) 1 d| ≤
      (1 + Real.log (d + 2)) / 12 := by
  let f : ℝ → ℝ := fun x => x * Real.log x
  let N := d - 1
  have hN : 0 < N := by dsimp [N]; omega
  have hcast : ((N : ℕ) : ℝ) = (d : ℝ) - 1 := by
    dsimp [N]
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  have hend : (1 : ℝ) + (N : ℝ) * 1 = (d : ℝ) := by
    rw [hcast]
    ring
  have hint : IntervalIntegrable f volume 1 (1 + (N : ℝ) * 1) := by
    rw [hend]
    exact Real.continuous_mul_log.intervalIntegrable _ _
  have hdec := sum_trapezoidal_error_adjacent_intervals
    (f := f) (a := (1 : ℝ)) (h := (1 : ℝ)) hN hint
  rw [hend] at hdec
  have hleft (i : ℕ) : (1 : ℝ) + (i : ℝ) * 1 = (i : ℝ) + 1 := by ring
  have hright (i : ℕ) : (1 : ℝ) + ((i : ℝ) + 1) * 1 = (i : ℝ) + 2 := by ring
  simp_rw [hleft, hright] at hdec
  have hh := harmonic_le_one_add_log N
  have hlog : Real.log (N : ℝ) ≤ Real.log (d + 2) := by
    apply Real.log_le_log (by exact_mod_cast hN)
    exact_mod_cast (show N ≤ d + 2 by dsimp [N]; omega)
  change |trapezoidal_error f N 1 (d : ℝ)| ≤ _
  rw [← hdec]
  calc
    |∑ i ∈ range N, trapezoidal_error f 1 ((i : ℝ) + 1) ((i : ℝ) + 2)| ≤
        ∑ i ∈ range N, |trapezoidal_error f 1 ((i : ℝ) + 1) ((i : ℝ) + 2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range N, 1 / (12 * ((i : ℝ) + 1)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact abs_trapezoidal_error_mul_log_unit i
    _ = (1 / 12 : ℝ) * (harmonic N : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      push_cast
      field_simp [show (i : ℝ) + 1 ≠ 0 by positivity]
    _ ≤ (1 / 12 : ℝ) * (1 + Real.log (N : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hh (by norm_num)
    _ ≤ (1 + Real.log (d + 2)) / 12 := by
      linarith


theorem log_factorial_pred {d : ℕ} (hd : 0 < d) :
    Real.log ((d - 1).factorial : ℝ) = Real.log (d.factorial : ℝ) - Real.log d := by
  cases d with
  | zero => omega
  | succ n =>
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      rw [Real.log_mul (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)
        (by positivity : (n.factorial : ℝ) ≠ 0)]
      push_cast
      ring

/-- The leading Euler--Maclaurin expression in the reference-energy lemma. -/
noncomputable def tentReferenceMain (d : ℕ) : ℝ :=
  (d : ℝ) ^ 2 * Real.log d / 2 - 3 * (d : ℝ) ^ 2 / 4 +
    (d : ℝ) * Real.log (2 * Real.pi) / 2

/-- Exact decomposition of the error in the tent logarithm sum. -/
theorem tentLogSum_error_eq {d : ℕ} (hd : 2 ≤ d) :
    (∑ h ∈ Icc 1 (d - 1), ((d : ℝ) - (h : ℝ)) * Real.log (h : ℝ)) =
      tentReferenceMain d + (d : ℝ) * stirlingLogError d - 1 / 4 -
        trapezoidal_error (fun x : ℝ => x * Real.log x) (d - 1) 1 d := by
  rw [tentLogSum_eq_log_factorial_sub]
  change (d : ℝ) * Real.log ((d - 1).factorial : ℝ) - weightedLogSum d = _
  rw [log_factorial_pred (by omega : 0 < d),
    log_factorial_eq_main_add_stirlingLogError (by omega : 0 < d),
    weightedLogSum_eq_main_add_trapezoidal_error hd]
  unfold tentReferenceMain
  ring

/-- Explicit `O(log(d+2))` bound for the reference tent sum. -/
theorem abs_tentLogSum_sub_main_le {d : ℕ} (hd : 2 ≤ d) :
    |(∑ h ∈ Icc 1 (d - 1), ((d : ℝ) - (h : ℝ)) * Real.log (h : ℝ)) -
      tentReferenceMain d| ≤ (5 + Real.log (d + 2)) / 12 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have he0 := stirlingLogError_nonneg (d := d) (by omega)
  have he1 := stirlingLogError_le (d := d) (by omega)
  have ht := abs_trapezoidal_error_mul_log hd
  have hprod0 : 0 ≤ (d : ℝ) * stirlingLogError d := mul_nonneg hdpos.le he0
  have hprod1 : (d : ℝ) * stirlingLogError d ≤ 1 / 12 := by
    calc
      (d : ℝ) * stirlingLogError d ≤ d * (1 / (12 * d)) :=
        mul_le_mul_of_nonneg_left he1 hdpos.le
      _ = 1 / 12 := by field_simp
  have hid := tentLogSum_error_eq hd
  rw [hid, abs_le]
  have ht' := abs_le.mp ht
  constructor <;> linarith


/-- The same explicit estimate for every natural `d`, including the two
finite cases not covered by the trapezoidal proof. -/
theorem abs_tentLogSum_sub_main_le_all (d : ℕ) :
    |(∑ h ∈ Icc 1 (d - 1), ((d : ℝ) - (h : ℝ)) * Real.log (h : ℝ)) -
      tentReferenceMain d| ≤ (5 + Real.log (d + 2)) / 12 := by
  by_cases hd : 2 ≤ d
  · exact abs_tentLogSum_sub_main_le hd
  have hd01 : d = 0 ∨ d = 1 := by omega
  rcases hd01 with rfl | rfl
  · have hlog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    norm_num [tentReferenceMain]
    positivity
  · have hlog2lo : (69 / 100 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hlog2hi : Real.log 2 < (7 / 10 : ℝ) := by
      linarith [Real.log_two_lt_d9]
    have hlog32 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
      convert Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num) using 1
      norm_num
    have hlog3split : Real.log 3 = Real.log (3 / 2 : ℝ) + Real.log 2 := by
      calc
        Real.log 3 = Real.log ((3 / 2 : ℝ) * 2) := by norm_num
        _ = _ := Real.log_mul (by norm_num : (3 / 2 : ℝ) ≠ 0)
          (by norm_num : (2 : ℝ) ≠ 0)
    have hlogpisplit : Real.log Real.pi = Real.log 3 + Real.log (Real.pi / 3) := by
      calc
        Real.log Real.pi = Real.log (3 * (Real.pi / 3)) := by congr 2; ring
        _ = _ := Real.log_mul (by norm_num : (3 : ℝ) ≠ 0)
          (by positivity : (Real.pi / 3 : ℝ) ≠ 0)
    have hlogpi3 : Real.log (Real.pi / 3) ≤ 1 / 3 := by
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < Real.pi / 3)
      linarith [Real.pi_le_four]
    have h23 : Real.log 2 ≤ Real.log 3 :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num)
    have h3pi : Real.log 3 ≤ Real.log Real.pi :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 3) Real.pi_gt_three.le
    have hsplit : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi := by
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero]
    have hlog3nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    rw [abs_le]
    norm_num [tentReferenceMain]
    rw [hsplit]
    constructor <;> linarith

end LargestTypicalDegrees
