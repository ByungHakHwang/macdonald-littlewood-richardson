import QtSelection.Geometry.Character.SchurGenuineCharacter
import QtSelection.Geometry.Character.TwistedCharacterPairing

/-!
# Schur support of a trace twisted by a commuting operator

A commuting operator weights the trace on each isotypic component, but
cannot create a new Schur component. The vanishing test is the dimension
of the corresponding equivariant Hom space.
-/

universe u

noncomputable section

open CategoryTheory

namespace QtSelection.Geometry.Character

variable {K G : Type u} [Field K] [Group G]

/-- The weighted character of a representation with a chosen linear endomorphism. -/
def twistedCharacter (V : FDRep K G) (T : Module.End K V) (g : G) : K :=
  LinearMap.trace K V (T * V.ρ g)

theorem twistedCharacter_conj (V : FDRep K G) (T : Module.End K V)
    (hT : ∀ g, Commute T (V.ρ g)) (g h : G) :
    twistedCharacter V T (h * g * h⁻¹) = twistedCharacter V T g := by
  unfold twistedCharacter
  rw [V.ρ.map_mul, V.ρ.map_mul]
  have ht : T * ((V.ρ h * V.ρ g) * V.ρ h⁻¹) =
      (V.ρ h * (T * V.ρ g)) * V.ρ h⁻¹ := by
    rw [← mul_assoc, ← mul_assoc, (hT h).eq]
    simp only [mul_assoc]
  rw [ht, LinearMap.trace_mul_comm K, ← mul_assoc, ← V.ρ.map_mul, inv_mul_cancel, V.ρ.map_one, one_mul]

section Schur

open QtSelection.Jack

variable (K α : Type u) [Field K] [CharZero K] [Fintype α] [DecidableEq α]
variable {N : ℕ}

local notation "G" => Equiv.Perm α
local notation "d" => Fintype.card α
local notation "VSpace" => TauCeti.symmetricHomogeneousSubmodule (Fin N) K (Fintype.card α)

/-- The Frobenius vector of a weighted symmetric-group trace. -/
def hallTwistedFrobeniusVector (h : Fintype.card α ≤ N) (V : FDRep K G) (T : Module.End K V) :
    VSpace :=
  (parameterFreePowerBasis N d h K).equivFun.symm
    (frobeniusCoefficients fun p ↦ twistedCharacter V T
      (Classical.choose (partition_surjective (α := α) p)))

theorem hallClassFunction_hallTwistedFrobeniusVector (h : Fintype.card α ≤ N)
    (V : FDRep K G) (T : Module.End K V) (hT : ∀ g, Commute T (V.ρ g)) :
    hallClassFunction K α h (hallTwistedFrobeniusVector K α h V T) = twistedCharacter V T := by
  funext g
  rw [hallClassFunction_apply, hallTwistedFrobeniusVector, LinearEquiv.apply_symm_apply,
    frobeniusCoefficients, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr
      (partitionZ_pos g.partition).ne'), one_mul]
  let s := Classical.choose (partition_surjective (α := α) g.partition)
  have hs : s.partition = g.partition :=
    Classical.choose_spec (partition_surjective (α := α) g.partition)
  obtain ⟨x, hx⟩ := isConj_iff.mp (Equiv.Perm.partition_eq_of_isConj.mpr hs)
  exact (twistedCharacter_conj V T hT s x).symm.trans (congrArg (twistedCharacter V T) hx)

theorem hallTwistedFrobeniusVector_schurCoordinate_eq_zero_of_finrank_hom_eq_zero
    (h : Fintype.card α ≤ N) (V : FDRep K G) (T : Module.End K V)
    (hT : ∀ g, Commute T (V.ρ g)) (p : (d).Partition)
    (hHom : Module.finrank K (hallSchurCharacterRepresentation K α h p ⟶ V) = 0) :
    (hallSchurBasis K α h).repr (hallTwistedFrobeniusVector K α h V T) p = 0 := by
  rw [← hallClassFunction_pairing_schur, hallClassFunction_hallTwistedFrobeniusVector K α h V T hT,
    ← hallSchurCharacterRepresentation_character K α h p]
  exact twistedCharacterPairing_eq_zero_of_finrank_hom_eq_zero _ V T hHom

end Schur

end QtSelection.Geometry.Character
