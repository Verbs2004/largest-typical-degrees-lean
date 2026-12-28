import Mathlib

/-!
# Euler's divisor recurrence for ordinary integer partitions

The proof is finite double counting.  No asymptotic or analytic input is used.
-/

open scoped BigOperators Nat
open Finset

namespace HardyRamanujan

/-- The number of partitions of `n`, as a natural number. -/
noncomputable def pcount (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

lemma sum_divisors_eq_antidiagonal_fst (k : ℕ) :
    (∑ d ∈ k.divisors, d) = ∑ x ∈ k.divisorsAntidiagonal, x.1 := by
  exact (Nat.sum_divisorsAntidiagonal (fun d _ => d)).symm

lemma divisor_recurrence_expansion (n : ℕ) (F : ℕ → ℕ) :
    (∑ k ∈ Icc 1 n, (∑ d ∈ k.divisors, d) * F (n - k)) =
      ∑ d ∈ Icc 1 n, ∑ m ∈ Icc 1 (n / d), d * F (n - d * m) := by
  simp_rw [sum_divisors_eq_antidiagonal_fst, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_sigma']
  conv_rhs => rw [Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => ⟨x.2.1, x.2.2⟩)
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hx ⊢
    obtain ⟨⟨hk1, hkn⟩, hkprod, hk0⟩ := hx
    have hd0 : x.2.1 ≠ 0 := by grind
    have hm0 : x.2.2 ≠ 0 := by grind
    have hdpos : 0 < x.2.1 := Nat.pos_of_ne_zero hd0
    have hmpos : 0 < x.2.2 := Nat.pos_of_ne_zero hm0
    have hdk : x.2.1 ≤ x.1 := by
      apply Nat.le_of_dvd (Nat.pos_of_ne_zero hk0)
      exact ⟨x.2.2, hkprod.symm⟩
    have hmn : x.2.2 ≤ n / x.2.1 := by
      apply (Nat.le_div_iff_mul_le hdpos).2
      rw [Nat.mul_comm, hkprod]
      exact hkn
    exact ⟨⟨Nat.pos_of_ne_zero hd0, hdk.trans hkn⟩, Nat.pos_of_ne_zero hm0, hmn⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hx hy
    have hp : x.2 = y.2 := congrArg (fun z : Σ _ : ℕ, ℕ => (z.1, z.2)) hxy
    have hkl : x.1 = y.1 := by rw [← hx.2.1, ← hy.2.1, hp]
    exact Sigma.ext hkl (heq_of_eq hp)
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
    refine ⟨⟨y.1 * y.2, (y.1, y.2)⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
    have hdpos : 0 < y.1 := hy.1.1
    have hmpos : 0 < y.2 := hy.2.1
    have hprod : y.1 * y.2 ≤ n := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hdpos).1 hy.2.2
    exact ⟨⟨Nat.mul_pos hdpos hmpos, hprod⟩, trivial,
      Nat.mul_ne_zero (Nat.ne_of_gt hdpos) (Nat.ne_of_gt hmpos)⟩
  · intro x hx
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hx
    rw [← hx.2.1]

lemma sum_fin_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ d : Fin n, f (d.1 + 1)) = ∑ d ∈ Icc 1 n, f d := by
  rw [show Icc 1 n = Ico 1 (n + 1) by ext; simp, Finset.sum_Ico_eq_sum_range,
    Fin.sum_univ_eq_sum_range (fun k => f (k + 1)) n]
  simp only [Nat.add_sub_cancel, Nat.add_comm]

/-- Data obtained by adding `m` copies of `d` to a partition of `n - d*m`. -/
abbrev AddData (n : ℕ) :=
  Σ d : Fin n, Σ m : Fin (n / (d.1 + 1)), Nat.Partition (n - (d.1 + 1) * (m.1 + 1))

/-- A partition, a possible part size, and an index among its occurrences. -/
abbrev MarkData (n : ℕ) :=
  Σ p : Nat.Partition n, Σ d : Fin n, Fin (p.parts.count (d.1 + 1))

lemma replicate_le_of_le_count {n d m : ℕ} {p : Nat.Partition n}
    (hm : m ≤ p.parts.count d) : Multiset.replicate m d ≤ p.parts := by
  rw [Multiset.le_iff_count]
  intro a
  rw [Multiset.count_replicate]
  split_ifs with h
  · simpa [h] using hm
  · exact Nat.zero_le _

lemma mul_le_of_le_count {n d m : ℕ} {p : Nat.Partition n}
    (hm : m ≤ p.parts.count d) : d * m ≤ n := by
  have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel (replicate_le_of_le_count hm))
  rw [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, p.parts_sum] at hsum
  simp only [Nat.cast_id] at hsum
  rw [Nat.mul_comm]
  omega

lemma added_part_mul_le {n d m : ℕ} (hd : 0 < d) (hm : m < n / d) : d * (m + 1) ≤ n := by
  rw [Nat.mul_comm]
  apply (Nat.le_div_iff_mul_le hd).1
  exact hm

/-- Add copies of a positive part, with the required arithmetic proof packaged. -/
def addedPartition {n d m : ℕ} (μ : Nat.Partition (n - d * m))
    (hd : 0 < d) (hdm : d * m ≤ n) : Nat.Partition n where
  parts := μ.parts + Multiset.replicate m d
  parts_pos := by
    intro i hi
    rw [Multiset.mem_add] at hi
    rcases hi with hi | hi
    · exact μ.parts_pos hi
    · rw [Multiset.eq_of_mem_replicate hi]
      exact hd
  parts_sum := by
    rw [Multiset.sum_add, μ.parts_sum, Multiset.sum_replicate, nsmul_eq_mul]
    simp only [Nat.cast_id]
    rw [Nat.mul_comm d m] at hdm ⊢
    exact Nat.sub_add_cancel hdm

@[simp] lemma addedPartition_parts {n d m : ℕ} (μ : Nat.Partition (n - d * m))
    (hd : 0 < d) (hdm : d * m ≤ n) :
    (addedPartition μ hd hdm).parts = μ.parts + Multiset.replicate m d := rfl

/-- Remove copies of a part whose multiplicity is at most its count in `p`. -/
def removedPartition {n d m : ℕ} (p : Nat.Partition n)
    (hm : m ≤ p.parts.count d) : Nat.Partition (n - d * m) where
  parts := p.parts - Multiset.replicate m d
  parts_pos := by
    intro i hi
    apply p.parts_pos
    rw [← Multiset.count_pos]
    exact (Nat.zero_le _).trans_lt (Multiset.mem_sub.mp hi)
  parts_sum := by
    have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel (replicate_le_of_le_count hm))
    rw [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, p.parts_sum] at hsum
    simp only [Nat.cast_id] at hsum
    rw [Nat.mul_comm d m]
    omega

@[simp] lemma removedPartition_parts {n d m : ℕ} (p : Nat.Partition n)
    (hm : m ≤ p.parts.count d) :
    (removedPartition p hm).parts = p.parts - Multiset.replicate m d := rfl

/-- Add the copies and remember the resulting partition and one distinguished occurrence. -/
def addToMark {n : ℕ} (x : AddData n) : MarkData n := by
  let d := x.1.1 + 1
  let m := x.2.1.1 + 1
  have hd : 0 < d := by omega
  have hdm : d * m ≤ n := added_part_mul_le hd x.2.1.isLt
  let p : Nat.Partition n := addedPartition x.2.2 hd hdm
  refine ⟨p, x.1, ⟨x.2.1.1, ?_⟩⟩
  change x.2.1.1 < p.parts.count d
  have hc : p.parts.count d = x.2.2.parts.count d + m := by
    rw [show p.parts = x.2.2.parts + Multiset.replicate m d from rfl,
      Multiset.count_add, Multiset.count_replicate]
    simp
  omega

/-- Remove all copies up to the distinguished occurrence. -/
def markToAdd {n : ℕ} (y : MarkData n) : AddData n := by
  let d := y.2.1.1 + 1
  let m := y.2.2.1 + 1
  have hd : 0 < d := by omega
  have hm : m ≤ y.1.parts.count d := y.2.2.isLt
  have hdm : d * m ≤ n := mul_le_of_le_count hm
  have hmdiv : m ≤ n / d := by
    apply (Nat.le_div_iff_mul_le hd).2
    rwa [Nat.mul_comm]
  let μ : Nat.Partition (n - d * m) := removedPartition y.1 hm
  have hmfin : y.2.2.1 < n / (y.2.1.1 + 1) := by
    dsimp [d, m] at hmdiv
    omega
  exact ⟨y.2.1, ⟨y.2.2.1, hmfin⟩, μ⟩

/-- The finite double-counting equivalence. -/
def addMarkEquiv (n : ℕ) : AddData n ≃ MarkData n where
  toFun := addToMark
  invFun := markToAdd
  left_inv := by
    intro x
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    have hM : (markToAdd (addToMark x)).2.1 = x.2.1 := Fin.ext rfl
    apply Sigma.ext hM
    cases hM
    apply heq_of_eq
    apply Nat.Partition.ext
    change (x.2.2.parts + Multiset.replicate (x.2.1.1 + 1) (x.1.1 + 1)) -
      Multiset.replicate (x.2.1.1 + 1) (x.1.1 + 1) = x.2.2.parts
    exact Multiset.add_sub_cancel_right
  right_inv := by
    rintro ⟨p, d, i⟩
    have hm : i.1 + 1 ≤ p.parts.count (d.1 + 1) := i.isLt
    have hle := replicate_le_of_le_count hm
    let z := addToMark (markToAdd ⟨p, d, i⟩)
    have hp : z.1 = p := by
      apply Nat.Partition.ext
      change (p.parts - Multiset.replicate (i.1 + 1) (d.1 + 1)) +
        Multiset.replicate (i.1 + 1) (d.1 + 1) = p.parts
      exact Multiset.sub_add_cancel hle
    have hD : z.2.1 = d := rfl
    have hI : z.2.2.1 = i.1 := rfl
    change z = ⟨p, d, i⟩
    clear_value z
    apply Sigma.ext hp
    cases hp
    apply heq_of_eq
    apply Sigma.ext hD
    cases hD
    apply heq_of_eq
    apply Fin.ext
    exact hI

lemma sum_weight_count {n : ℕ} (p : Nat.Partition n) :
    (∑ d : Fin n, (d.1 + 1) * p.parts.count (d.1 + 1)) = n := by
  rw [sum_fin_succ_eq_sum_Icc n (fun d => d * p.parts.count d)]
  have hsub : p.parts.toFinset ⊆ Icc 1 n := by
    intro d hd
    rw [Multiset.mem_toFinset] at hd
    exact Finset.mem_Icc.mpr ⟨p.parts_pos hd, p.le_of_mem_parts hd⟩
  calc
    (∑ d ∈ Icc 1 n, d * p.parts.count d) = ∑ d ∈ p.parts.toFinset, d * p.parts.count d := by
      symm
      apply Finset.sum_subset hsub
      intro d _ hd
      have hd0 : p.parts.count d = 0 := Multiset.count_eq_zero.mpr (by simpa using hd)
      simp [hd0]
    _ = ∑ d ∈ p.parts.toFinset, p.parts.count d • d := by
      apply Finset.sum_congr rfl
      intro d _
      simp [Nat.mul_comm]
    _ = p.parts.sum := (Finset.sum_multiset_count p.parts).symm
    _ = n := p.parts_sum

lemma addData_weight (n : ℕ) :
    (∑ x : AddData n, (x.1.1 + 1)) = n * pcount n := by
  have h := Fintype.sum_equiv (addMarkEquiv n) (fun x => x.1.1 + 1)
    (fun y => y.2.1.1 + 1) (fun _ => rfl)
  calc
    (∑ x : AddData n, (x.1.1 + 1)) = ∑ y : MarkData n, (y.2.1.1 + 1) := by
      simpa only using h
    _ = n * pcount n := by
      rw [Fintype.sum_sigma (fun y : MarkData n => (y.2.1.1 + 1 : ℕ))]
      simp_rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      simp [sum_weight_count, pcount, Nat.mul_comm]

lemma partition_recurrence_fin (n : ℕ) :
    n * pcount n = ∑ d : Fin n, ∑ m : Fin (n / (d.1 + 1)),
      (d.1 + 1) * pcount (n - (d.1 + 1) * (m.1 + 1)) := by
  rw [← addData_weight, Fintype.sum_sigma (fun x : AddData n => (x.1.1 + 1 : ℕ))]
  simp_rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, pcount]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro m _
  exact Nat.mul_comm _ _

lemma sum_divisors_eq_antidiagonal_snd (k : ℕ) :
    (∑ d ∈ k.divisors, d) = ∑ x ∈ k.divisorsAntidiagonal, x.2 := by
  calc
    (∑ d ∈ k.divisors, d) = ∑ d ∈ k.divisors, k / d :=
      (Nat.sum_div_divisors k (fun d => d)).symm
    _ = ∑ x ∈ k.divisorsAntidiagonal, x.2 :=
      (Nat.sum_divisorsAntidiagonal (fun _ m => m)).symm

lemma divisor_recurrence_expansion_snd (n : ℕ) (F : ℕ → ℕ) :
    (∑ k ∈ Icc 1 n, (∑ d ∈ k.divisors, d) * F (n - k)) =
      ∑ d ∈ Icc 1 n, ∑ m ∈ Icc 1 (n / d), m * F (n - d * m) := by
  simp_rw [sum_divisors_eq_antidiagonal_snd, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_sigma']
  conv_rhs => rw [Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => ⟨x.2.1, x.2.2⟩)
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hx ⊢
    obtain ⟨⟨hk1, hkn⟩, hkprod, hk0⟩ := hx
    have hd0 : x.2.1 ≠ 0 := by grind
    have hm0 : x.2.2 ≠ 0 := by grind
    have hdpos : 0 < x.2.1 := Nat.pos_of_ne_zero hd0
    have hdk : x.2.1 ≤ x.1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) ⟨x.2.2, hkprod.symm⟩
    have hmn : x.2.2 ≤ n / x.2.1 := by
      apply (Nat.le_div_iff_mul_le hdpos).2
      rw [Nat.mul_comm, hkprod]
      exact hkn
    exact ⟨⟨Nat.pos_of_ne_zero hd0, hdk.trans hkn⟩, Nat.pos_of_ne_zero hm0, hmn⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hx hy
    have hp : x.2 = y.2 := congrArg (fun z : Σ _ : ℕ, ℕ => (z.1, z.2)) hxy
    have hkl : x.1 = y.1 := by rw [← hx.2.1, ← hy.2.1, hp]
    exact Sigma.ext hkl (heq_of_eq hp)
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
    refine ⟨⟨y.1 * y.2, (y.1, y.2)⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
    have hdpos : 0 < y.1 := hy.1.1
    have hmpos : 0 < y.2 := hy.2.1
    have hprod : y.1 * y.2 ≤ n := by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hdpos).1 hy.2.2
    exact ⟨⟨Nat.mul_pos hdpos hmpos, hprod⟩, trivial,
      Nat.mul_ne_zero (Nat.ne_of_gt hdpos) (Nat.ne_of_gt hmpos)⟩
  · intro x hx
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hx
    rw [← hx.2.1]

/-- Euler's divisor recurrence for ordinary partitions. -/
theorem partition_recurrence (n : ℕ) :
    n * pcount n = ∑ k ∈ Icc 1 n, (∑ d ∈ k.divisors, d) * pcount (n - k) := by
  calc
    n * pcount n = ∑ d : Fin n, ∑ m : Fin (n / (d.1 + 1)),
        (d.1 + 1) * pcount (n - (d.1 + 1) * (m.1 + 1)) := partition_recurrence_fin n
    _ = ∑ d ∈ Icc 1 n, ∑ m ∈ Icc 1 (n / d), d * pcount (n - d * m) := by
      rw [sum_fin_succ_eq_sum_Icc n (fun d => ∑ m : Fin (n / d), d * pcount (n - d * (m.1 + 1)))]
      apply Finset.sum_congr rfl
      intro d _
      rw [sum_fin_succ_eq_sum_Icc (n / d) (fun m => d * pcount (n - d * m))]
    _ = ∑ k ∈ Icc 1 n, (∑ d ∈ k.divisors, d) * pcount (n - k) :=
      (divisor_recurrence_expansion n pcount).symm

theorem partition_recurrence_fin_snd (n : ℕ) :
    n * pcount n = ∑ d : Fin n, ∑ m : Fin (n / (d.1 + 1)),
      (m.1 + 1) * pcount (n - (d.1 + 1) * (m.1 + 1)) := by
  calc
    n * pcount n = ∑ k ∈ Icc 1 n, (∑ d ∈ k.divisors, d) * pcount (n - k) :=
      partition_recurrence n
    _ = ∑ d ∈ Icc 1 n, ∑ m ∈ Icc 1 (n / d), m * pcount (n - d * m) :=
      divisor_recurrence_expansion_snd n pcount
    _ = ∑ d : Fin n, ∑ m : Fin (n / (d.1 + 1)),
        (m.1 + 1) * pcount (n - (d.1 + 1) * (m.1 + 1)) := by
      symm
      rw [sum_fin_succ_eq_sum_Icc n (fun d => ∑ m : Fin (n / d), (m.1 + 1) * pcount (n - d * (m.1 + 1)))]
      apply Finset.sum_congr rfl
      intro d _
      rw [sum_fin_succ_eq_sum_Icc (n / d) (fun m => m * pcount (n - d * m))]

end HardyRamanujan
