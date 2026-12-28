import SpechtExtremes

/-!
# Rank transport for Specht representations

A shape of proved rank `n` naturally carries a representation of `Sym n`, by
conjugating permutations with the canonical equivalence `Fin μ.card ≃ Fin n`.
This file makes that transport explicit and shows that it preserves trivial and
sign representations.
-/

namespace LargestTypicalDegrees

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The symmetric-group isomorphism induced by a rank equality. -/
def permRankMulEquiv {m n : ℕ} (h : m = n) : Sym m ≃* Sym n :=
  Equiv.permCongrHom (Fin.castOrderIso h).toEquiv

/-- Transport a representation along a rank equality. -/
def rankTransportRep (𝕜 : Type*) [Semiring 𝕜] {m n : ℕ}
    {V : Type*} [AddCommMonoid V] [Module 𝕜 V]
    (ρ : Representation 𝕜 (Sym m) V) (h : m = n) :
    Representation 𝕜 (Sym n) V :=
  ρ.comp (permRankMulEquiv h.symm).toMonoidHom

/-- Transport of representation equivalences along a monoid homomorphism. -/
def representationEquivCompHom {𝕜 G H V W : Type*} [Semiring 𝕜]
    [Monoid G] [Monoid H] [AddCommMonoid V] [AddCommMonoid W]
    [Module 𝕜 V] [Module 𝕜 W] {ρ : Representation 𝕜 G V}
    {σ : Representation 𝕜 G W} (φ : H →* G) (e : ρ.Equiv σ) :
    Representation.Equiv (ρ := (ρ.comp φ : Representation 𝕜 H V))
      (σ := (σ.comp φ : Representation 𝕜 H W)) :=
  Representation.Equiv.mk e.toLinearEquiv (fun g => e.1.2 (φ g))

/-- Rank transport fixes the trivial representation. -/
theorem rankTransportTrivial (𝕜 : Type*) [Semiring 𝕜] {m n : ℕ} (h : m = n) :
    rankTransportRep 𝕜 (Representation.trivial 𝕜 (Sym m) 𝕜) h =
      Representation.trivial 𝕜 (Sym n) 𝕜 := by
  simp [rankTransportRep, Representation.trivial]

/-- Rank transport preserves the sign representation. -/
theorem rankTransportScalarSign (𝕜 : Type*) [Field 𝕜] {m n : ℕ} (h : m = n) :
    rankTransportRep 𝕜 (scalarSignRepresentation 𝕜 m) h =
      scalarSignRepresentation 𝕜 n := by
  apply DFunLike.ext _ _
  intro g
  apply LinearMap.ext
  intro z
  simp [rankTransportRep, scalarSignRepresentation_apply, signScalar,
    permRankMulEquiv, Equiv.Perm.sign_permCongr]

/-- A Specht representation at a certified rank. -/
abbrev rankTransportSpecht (𝕜 : Type*) [CommRing 𝕜] (μ : YoungDiagram)
    {n : ℕ} (h : μ.card = n) : Representation 𝕜 (Sym n) (spechtSubmodule 𝕜 μ) :=
  rankTransportRep 𝕜 (spechtRepresentation 𝕜 μ) h

/-- The rank-transported one-row Specht representation is trivial. -/
noncomputable def rankTrivialSpechtEquiv (n : ℕ) :
    (rankTransportSpecht ℂ (trivialShape n) (card_trivialShape n)).Equiv
      (Representation.trivial ℂ (Sym n) ℂ) := by
  let e := representationEquivCompHom
    (permRankMulEquiv (card_trivialShape n).symm).toMonoidHom (trivialSpechtEquiv n)
  have ht : (Representation.trivial ℂ (Sym (trivialShape n).card) ℂ).comp
      (permRankMulEquiv (card_trivialShape n).symm).toMonoidHom =
      Representation.trivial ℂ (Sym n) ℂ :=
    rankTransportTrivial ℂ (card_trivialShape n)
  rw [ht] at e
  exact e

/-- The rank-transported one-column Specht representation is the sign
representation. -/
noncomputable def rankSignSpechtEquiv (n : ℕ) :
    (rankTransportSpecht ℂ (signShape n) (card_signShape n)).Equiv
      (scalarSignRepresentation ℂ n) := by
  let e := representationEquivCompHom
    (permRankMulEquiv (card_signShape n).symm).toMonoidHom (signSpechtEquiv n)
  have ht : (scalarSignRepresentation ℂ (signShape n).card).comp
      (permRankMulEquiv (card_signShape n).symm).toMonoidHom =
      scalarSignRepresentation ℂ n :=
    rankTransportScalarSign ℂ (card_signShape n)
  rw [ht] at e
  exact e

end

end LargestTypicalDegrees
