import QtSelection.Geometry.Character.SchurVirtualCharacter

/-!
# Genuine representations with the Schur characters

The pairing of a Schur class function with its complete character is
one. This fixes the sign in the virtual-character realization and makes
Schur coefficients dimensions of equivariant Hom spaces.
-/

universe u

noncomputable section

open CategoryTheory

namespace QtSelection.Geometry.Character

variable (K α : Type u) [Field K] [CharZero K] [Fintype α] [DecidableEq α]
variable {N : ℕ}

local notation "G" => Equiv.Perm α
local notation "Parts" => Nat.Partition (Fintype.card α)

private theorem self_pair_complete_schur (h : Fintype.card α ≤ N) (p : Parts) :
    (Nat.card G : K)⁻¹ * ∑ σ : G, (hallCompleteRepresentation K α p).character σ *
      hallSchurClassFunction K α h p σ⁻¹ = 1 := by
  classical
  rw [hallCompleteRepresentation_character K α h p, hallClassFunction_pairing_schur,
    hallCompleteVector_eq_sum_kostka]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single p]
  · rw [← hallSchurBasis_apply K α h p, Module.Basis.repr_self_apply, TauCeti.kostkaNumber_self]
    simp
  · intro q _ hq
    rw [← hallSchurBasis_apply K α h q, Module.Basis.repr_self_apply]
    simp [hq]
  · simp

/-- The Schur class function is the character of a finite-dimensional representation. -/
theorem exists_hallSchurClassFunction_character (h : Fintype.card α ≤ N) (p : Parts) :
    ∃ W : FDRep K G, W.character = hallSchurClassFunction K α h p := by
  obtain ⟨W, hW | hW⟩ := hallSchurClassFunction_eq_or_neg K α h p
  · exact ⟨W, hW.symm⟩
  · have hcard : (Nat.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
    let _ : Invertible (Nat.card G : K) := invertibleOfNonzero hcard
    have hp := self_pair_complete_schur K α h p
    rw [hW] at hp
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at hp
    rw [FDRep.scalar_product_char_eq_finrank_equivariant] at hp
    have hp' : -(Module.finrank K (W ⟶ hallCompleteRepresentation K α p) : ℤ) = 1 := by
      exact_mod_cast hp
    omega

/-- A finite-dimensional representation realizing the Schur class function. -/
def hallSchurCharacterRepresentation (h : Fintype.card α ≤ N) (p : Parts) : FDRep K G :=
  Classical.choose (exists_hallSchurClassFunction_character K α h p)

@[simp]
theorem hallSchurCharacterRepresentation_character (h : Fintype.card α ≤ N) (p : Parts) :
    (hallSchurCharacterRepresentation K α h p).character = hallSchurClassFunction K α h p :=
  Classical.choose_spec (exists_hallSchurClassFunction_character K α h p)

/-- Schur coordinates of a Frobenius vector are dimensions of equivariant Hom spaces. -/
theorem hallFrobeniusVector_schurCoordinate_eq_finrank (h : Fintype.card α ≤ N)
    (V : FDRep K G) (p : Parts) :
    (hallSchurBasis K α h).repr (hallFrobeniusVector K α h V.ρ) p =
      (Module.finrank K (hallSchurCharacterRepresentation K α h p ⟶ V) : K) := by
  have hcard : (Nat.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  let _ : Invertible (Nat.card G : K) := invertibleOfNonzero hcard
  rw [← hallClassFunction_pairing_schur, hallClassFunction_hallFrobeniusVector,
    ← hallSchurCharacterRepresentation_character K α h p]
  exact FDRep.scalar_product_char_eq_finrank_equivariant _ _

end QtSelection.Geometry.Character
