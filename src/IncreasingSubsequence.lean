import Mathlib

/-!
# Increasing subsequences of a finite permutation

This file develops the exact finite counting underlying the union bound in the
paper's side-length lemma. No RSK statement is assumed here.
-/

open scoped BigOperators
open Function

namespace LargestTypicalDegrees.SideLength

/-- Strictly increasing `k`-tuples in `Fin n`. -/
abbrev IncreasingTuple (n k : ℕ) := {f : Fin k → Fin n // StrictMono f}

noncomputable instance (n k : ℕ) : Fintype (IncreasingTuple n k) :=
  Fintype.ofFinite _

namespace IncreasingTuple

/-- The underlying set of an increasing tuple. -/
def toFinset {n k : ℕ} (f : IncreasingTuple n k) : Finset (Fin n) :=
  Finset.univ.image f.1

@[simp] theorem card_toFinset {n k : ℕ} (f : IncreasingTuple n k) :
    f.toFinset.card = k := by
  classical
  rw [toFinset, Finset.card_image_of_injective _ f.2.injective]
  simp

/-- Increasing `k`-tuples are equivalently `k`-element subsets. -/
noncomputable def equivPowersetCard (n k : ℕ) :
    IncreasingTuple n k ≃ Set.powersetCard (Fin n) k where
  toFun f := ⟨f.toFinset, f.card_toFinset⟩
  invFun s := ⟨s.1.orderEmbOfFin s.2, (s.1.orderEmbOfFin s.2).strictMono⟩
  left_inv f := by
    apply Subtype.ext
    exact Finset.orderEmbOfFin_unique f.card_toFinset
      (fun x => by simp [toFinset]) f.2 |>.symm
  right_inv s := by
    apply Subtype.ext
    exact Finset.image_orderEmbOfFin_univ s.1 s.2

@[simp] theorem card_increasingTuple (n k : ℕ) :
    Fintype.card (IncreasingTuple n k) = Nat.choose n k := by
  classical
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (equivPowersetCard n k),
    Set.powersetCard.card]
  simp

end IncreasingTuple

/-- Permutations with prescribed values on an increasing position tuple. -/
abbrev ExtensionFiber {n k : ℕ} (f g : IncreasingTuple n k) :=
  {σ : Equiv.Perm (Fin n) // ∀ i, σ (f.1 i) = g.1 i}

noncomputable instance {n k : ℕ} (f g : IncreasingTuple n k) :
    Fintype (ExtensionFiber f g) := Fintype.ofFinite _

/-- The partial bijection sending the range of `f` to the range of `g`. -/
noncomputable def partialEquiv {n k : ℕ} (f g : IncreasingTuple n k) :
    Set.range f.1 ≃ Set.range g.1 :=
  (Equiv.ofInjective f.1 f.2.injective).symm.trans
    (Equiv.ofInjective g.1 g.2.injective)

/-- Range-restriction form of an extension fiber. -/
noncomputable def extensionFiberEquivRange {n k : ℕ} (f g : IncreasingTuple n k) :
    ExtensionFiber f g ≃
      {σ : Equiv.Perm (Fin n) // ∀ x : Set.range f.1, σ x = partialEquiv f g x} where
  toFun σ := ⟨σ.1, by
    rintro ⟨x, i, rfl⟩
    simpa [partialEquiv] using σ.2 i⟩
  invFun σ := ⟨σ.1, by
    intro i
    simpa [partialEquiv] using σ.2 ⟨f.1 i, ⟨i, rfl⟩⟩⟩
  left_inv σ := by apply Subtype.ext; rfl
  right_inv σ := by apply Subtype.ext; rfl

@[simp] theorem card_range_increasingTuple {n k : ℕ} (f : IncreasingTuple n k) :
    Fintype.card (Set.range f.1) = k := by
  classical
  calc
    Fintype.card (Set.range f.1) = Fintype.card (Fin k) :=
      (Fintype.card_congr (Equiv.ofInjective f.1 f.2.injective)).symm
    _ = k := Fintype.card_fin k

@[simp] theorem card_compl_range_increasingTuple {n k : ℕ}
    (f : IncreasingTuple n k) :
    Fintype.card ((Set.range f.1)ᶜ : Set (Fin n)) = n - k := by
  classical
  change Fintype.card {x : Fin n // x ∉ Set.range f.1} = n - k
  rw [Fintype.card_subtype_compl, card_range_increasingTuple, Fintype.card_fin]

/-- Exactly `(n-k)!` permutations extend a prescribed injective map on `k`
points. -/
@[simp] theorem card_extensionFiber {n k : ℕ} (f g : IncreasingTuple n k) :
    Fintype.card (ExtensionFiber f g) = Nat.factorial (n - k) := by
  classical
  calc
    Fintype.card (ExtensionFiber f g) =
        Fintype.card (((Set.range f.1)ᶜ : Set (Fin n)) ≃ ((Set.range g.1)ᶜ : Set (Fin n))) :=
      Fintype.card_congr ((extensionFiberEquivRange f g).trans
        (Equiv.Set.compl (partialEquiv f g)))
    _ = Nat.factorial (Fintype.card ((Set.range f.1)ᶜ : Set (Fin n))) :=
      Fintype.card_equiv (partialEquiv f g).toCompl
    _ = Nat.factorial (n - k) := by rw [card_compl_range_increasingTuple]

/-- Permutations whose values on the fixed position tuple `f` increase. -/
abbrev FixedIncreasing {n k : ℕ} (f : IncreasingTuple n k) :=
  {σ : Equiv.Perm (Fin n) // StrictMono (σ ∘ f.1)}

noncomputable instance {n k : ℕ} (f : IncreasingTuple n k) :
    Fintype (FixedIncreasing f) := Fintype.ofFinite _

/-- The increasing tuple of values taken by a permutation in `FixedIncreasing f`. -/
def valueTuple {n k : ℕ} (f : IncreasingTuple n k) (σ : FixedIncreasing f) :
    IncreasingTuple n k := ⟨σ.1 ∘ f.1, σ.2⟩

/-- An extension fiber is the fiber of `valueTuple`. -/
noncomputable def extensionFiberEquivValueFiber {n k : ℕ}
    (f g : IncreasingTuple n k) :
    ExtensionFiber f g ≃ {σ : FixedIncreasing f // valueTuple f σ = g} where
  toFun σ := ⟨⟨σ.1, by
    have h : σ.1 ∘ f.1 = g.1 := funext σ.2
    rw [h]
    exact g.2⟩, by
      apply Subtype.ext
      exact funext σ.2⟩
  invFun σ := ⟨σ.1.1, fun i => congrArg (fun h : IncreasingTuple n k => h.1 i) σ.2⟩
  left_inv σ := by apply Subtype.ext; rfl
  right_inv σ := by apply Subtype.ext; rfl

/-- The exact number of permutations increasing on a fixed list of `k`
positions. -/
@[simp] theorem card_fixedIncreasing {n k : ℕ} (f : IncreasingTuple n k) :
    Fintype.card (FixedIncreasing f) = Nat.choose n k * Nat.factorial (n - k) := by
  classical
  calc
    Fintype.card (FixedIncreasing f) =
        Fintype.card (Σ g : IncreasingTuple n k,
          {σ : FixedIncreasing f // valueTuple f σ = g}) :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv (valueTuple f))).symm
    _ = ∑ g : IncreasingTuple n k,
          Fintype.card {σ : FixedIncreasing f // valueTuple f σ = g} :=
      Fintype.card_sigma
    _ = ∑ g : IncreasingTuple n k, Fintype.card (ExtensionFiber f g) := by
      apply Finset.sum_congr rfl
      intro g hg
      exact Fintype.card_congr (extensionFiberEquivValueFiber f g).symm
    _ = ∑ _g : IncreasingTuple n k, Nat.factorial (n - k) := by
      apply Finset.sum_congr rfl
      intro g hg
      exact card_extensionFiber f g
    _ = Nat.choose n k * Nat.factorial (n - k) := by simp

/-- `σ` has an increasing subsequence of length `k` when its values along
some strictly increasing `k`-tuple of positions are strictly increasing. -/
def HasIncreasingSubsequence {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∃ f : Fin k → Fin n, StrictMono f ∧ StrictMono (σ ∘ f)

/-- The elementary factorial lower bound `(k / e)^k ≤ k!`, obtained from
one term of the exponential series. -/
theorem pow_div_exp_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (Nat.factorial k : ℝ) := by
  rw [div_pow, Real.exp_one_pow]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
  have hk : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  have h' := (div_le_iff₀ hk).1 h
  nlinarith

/-- Algebraic form of the base in the exponential union bound. -/
theorem exponential_unionBound_base (n k : ℕ) (hk : 0 < k) :
    (n : ℝ) ^ k / (((k : ℝ) / Real.exp 1) ^ k * ((k : ℝ) / Real.exp 1) ^ k) =
      (Real.exp 1 ^ 2 * n / (k : ℝ) ^ 2) ^ k := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  simp only [div_pow, mul_pow, pow_two]
  field_simp

/-- The exponential form of the two-subset estimate, valid also at `k = 0`. -/
theorem choose_div_factorial_le_exponential (n k : ℕ) :
    (Nat.choose n k : ℝ) / Nat.factorial k ≤
      (Real.exp 1 ^ 2 * n / (k : ℝ) ^ 2) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hk : 0 < k := Nat.pos_of_ne_zero hk0
  have hfact := pow_div_exp_le_factorial k
  have hchoose : (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k / Nat.factorial k :=
    Nat.choose_le_pow_div k n
  have hA : 0 < ((k : ℝ) / Real.exp 1) ^ k :=
    pow_pos (div_pos (Nat.cast_pos.mpr hk) (Real.exp_pos 1)) k
  calc
    (Nat.choose n k : ℝ) / Nat.factorial k ≤
        ((n : ℝ) ^ k / Nat.factorial k) / Nat.factorial k :=
      div_le_div_of_nonneg_right hchoose (Nat.cast_nonneg _)
    _ = (n : ℝ) ^ k / (Nat.factorial k * Nat.factorial k) := by ring
    _ ≤ (n : ℝ) ^ k / (((k : ℝ) / Real.exp 1) ^ k *
          ((k : ℝ) / Real.exp 1) ^ k) := by
      apply div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg n) k)
        (mul_pos hA hA)
      exact mul_le_mul hfact hfact (pow_nonneg (div_nonneg (Nat.cast_nonneg k)
        (Real.exp_nonneg 1)) k) (Nat.cast_nonneg _)
    _ = (Real.exp 1 ^ 2 * n / (k : ℝ) ^ 2) ^ k :=
      exponential_unionBound_base n k hk

namespace HasIncreasingSubsequence

/-- The permutations having an increasing subsequence of length `k`. -/
abbrev Bad (n k : ℕ) := {σ : Equiv.Perm (Fin n) // HasIncreasingSubsequence σ k}

noncomputable instance (n k : ℕ) : Fintype (Bad n k) := Fintype.ofFinite _

/-- The disjoint union of all fixed-position events, before identifying their
overlaps in the union bound. -/
abbrev Cover (n k : ℕ) := Σ f : IncreasingTuple n k, FixedIncreasing f


/-- Forget the chosen position tuple. -/
def toBad {n k : ℕ} (x : Cover n k) : Bad n k :=
  ⟨x.2.1, ⟨x.1.1, x.1.2, x.2.2⟩⟩

theorem surjective_toBad (n k : ℕ) : Surjective (@toBad n k) := by
  classical
  intro σ
  let f : IncreasingTuple n k := ⟨Classical.choose σ.2, (Classical.choose_spec σ.2).1⟩
  let x : Cover n k := ⟨f, ⟨σ.1, (Classical.choose_spec σ.2).2⟩⟩
  exact ⟨x, by apply Subtype.ext; rfl⟩

/-- Sharp two-subset union bound on the number of permutations with an
increasing subsequence of length `k`. -/
theorem card_bad_le (n k : ℕ) :
    Fintype.card (Bad n k) ≤
      Nat.choose n k * (Nat.choose n k * Nat.factorial (n - k)) := by
  classical
  calc
    Fintype.card (Bad n k) ≤ Fintype.card (Cover n k) :=
      Fintype.card_le_of_surjective toBad (surjective_toBad n k)
    _ = ∑ f : IncreasingTuple n k, Fintype.card (FixedIncreasing f) :=
      Fintype.card_sigma
    _ = ∑ _f : IncreasingTuple n k, Nat.choose n k * Nat.factorial (n - k) := by
      apply Finset.sum_congr rfl
      intro f hf
      exact card_fixedIncreasing f
    _ = Nat.choose n k * (Nat.choose n k * Nat.factorial (n - k)) := by
      simp [Nat.mul_assoc]

/-- The factorial identity used to normalize the two-subset union bound. -/
theorem unionBound_mul_factorial {n k : ℕ} (hk : k ≤ n) :
    (Nat.choose n k * (Nat.choose n k * Nat.factorial (n - k))) * Nat.factorial k =
      Nat.choose n k * Nat.factorial n := by
  have h := Nat.choose_mul_factorial_mul_factorial hk
  calc
    (Nat.choose n k * (Nat.choose n k * Nat.factorial (n - k))) * Nat.factorial k =
        Nat.choose n k * (Nat.choose n k * Nat.factorial k * Nat.factorial (n - k)) := by
      ring
    _ = Nat.choose n k * Nat.factorial n := by rw [h]

/-- Under the uniform permutation law, the probability of an increasing
subsequence of length `k` is at most `choose n k / k!`. -/
theorem uniform_bad_le {n k : ℕ} (hk : k ≤ n) :
    (Fintype.card (Bad n k) : ℝ) / Nat.factorial n ≤
      (Nat.choose n k : ℝ) / Nat.factorial k := by
  have hn : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have hkpos : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  apply (div_le_div_iff₀ hn hkpos).2
  have hnat : Fintype.card (Bad n k) * Nat.factorial k ≤
      Nat.choose n k * Nat.factorial n := by
    calc
      Fintype.card (Bad n k) * Nat.factorial k ≤
          (Nat.choose n k * (Nat.choose n k * Nat.factorial (n - k))) *
            Nat.factorial k := Nat.mul_le_mul_right _ (card_bad_le n k)
      _ = Nat.choose n k * Nat.factorial n := unionBound_mul_factorial hk
  exact_mod_cast hnat

/-- Exponential tail bound for the longest increasing subsequence under a
uniform random permutation. -/
theorem uniform_bad_le_exponential {n k : ℕ} (hk : k ≤ n) :
    (Fintype.card (Bad n k) : ℝ) / Nat.factorial n ≤
      (Real.exp 1 ^ 2 * n / (k : ℝ) ^ 2) ^ k :=
  (uniform_bad_le hk).trans (choose_div_factorial_le_exponential n k)

end HasIncreasingSubsequence

end LargestTypicalDegrees.SideLength
