module

public import QtSelection.Geometry.Punctual.NilpotentCone

/-!
# Simultaneous nilpotent cones with free coordinates

The projection to the off-diagonal coordinates and any extra free
coordinates is finite, with a separate exponent bound for each block.
-/

@[expose] public noncomputable section

namespace QtSelection.Geometry.Punctual

open MvPolynomial

variable {α : Type*} {β : α → Type*} {R : Type*} [CommRing R]
  [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)]

/-- A family of matrices sharing one polynomial ring of labelled diagonal
coordinates. -/
abbrev blockDiagonalVariables (coeff : ∀ a, OffDiagonal (β a) → R) (a : α) :
    Matrix (β a) (β a) (MvPolynomial (Σ i, β i) R) :=
  matrixWithDiagonalVariables (Sigma.mk a) (coeff a)

/-- Equations imposing the nilpotent characteristic polynomial separately on
every block. -/
def blockNilpotentIdeal (coeff : ∀ a, OffDiagonal (β a) → R) :
    Ideal (MvPolynomial (Σ i, β i) R) :=
  Ideal.span (Set.range fun ak : α × ℕ ↦
    (blockDiagonalVariables coeff ak.1).charpoly.coeff ak.2 -
    (Polynomial.X ^ Fintype.card (β ak.1) : Polynomial (MvPolynomial (Σ i, β i) R)).coeff ak.2)

/-- The coordinate ring of the simultaneous nilpotent characteristic equations. -/
abbrev BlockNilpotentRing (coeff : ∀ a, OffDiagonal (β a) → R) :=
  MvPolynomial (Σ i, β i) R ⧸ blockNilpotentIdeal coeff

theorem blockNilpotent_charpoly_map (coeff : ∀ a, OffDiagonal (β a) → R) (a : α) :
    (blockDiagonalVariables coeff a).charpoly.map (Ideal.Quotient.mk (blockNilpotentIdeal coeff)) =
      (Polynomial.X : Polynomial (BlockNilpotentRing coeff)) ^ Fintype.card (β a) := by
  let q := Ideal.Quotient.mk (blockNilpotentIdeal coeff)
  let p : Polynomial (MvPolynomial (Σ i, β i) R) := Polynomial.X ^ Fintype.card (β a)
  have hPow : p.map q = (Polynomial.X : Polynomial (BlockNilpotentRing coeff)) ^ Fintype.card (β a) :=
    by simp [p]
  rw [← hPow]
  ext k
  simp only [Polynomial.coeff_map]
  have hmem : (blockDiagonalVariables coeff a).charpoly.coeff k - p.coeff k ∈
      blockNilpotentIdeal coeff := Ideal.subset_span ⟨(a, k), rfl⟩
  simpa only [map_sub, sub_eq_zero] using (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)

/-- The block equations are finite over the coefficient ring, with one pure
power relation for each diagonal entry. -/
theorem blockNilpotent_finite [Fintype α] [Nontrivial R]
    (coeff : ∀ a, OffDiagonal (β a) → R) : Module.Finite R (BlockNilpotentRing coeff) := by
  let g (i : Σ a, β a) := (blockDiagonalVariables coeff i.1).charpoly.eval (X i)
  apply finite_quotient_of_powers_eq_lower_totalDegree (blockNilpotentIdeal coeff)
    (fun i ↦ Fintype.card (β i.1)) g
  · intro i
    exact totalDegree_eval_charpoly_diagonal (Sigma.mk i.1) (coeff i.1) i.2
  · intro i
    let q := Ideal.Quotient.mk (blockNilpotentIdeal coeff)
    change q (X i ^ Fintype.card (β i.1)) = q ((blockDiagonalVariables coeff i.1).charpoly.eval (X i))
    rw [← Polynomial.eval_map_apply q, blockNilpotent_charpoly_map, Polynomial.eval_X_pow, map_pow]

/-- Over a reduced ring, the points of these equations are precisely the
tuples for which all the specialized matrices are nilpotent. -/
theorem blockNilpotentIdeal_le_ker_iff {S : Type*} [CommRing S] [IsReduced S]
    (coeff : ∀ a, OffDiagonal (β a) → R) (f : R →+* S) (d : (Σ a, β a) → S) :
    blockNilpotentIdeal coeff ≤ RingHom.ker (eval₂Hom f d) ↔
      ∀ a, IsNilpotent ((blockDiagonalVariables coeff a).map (eval₂Hom f d)) := by
  rw [blockNilpotentIdeal, Ideal.span_le]
  simp only [Set.range_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero,
    matrix_isNilpotent_iff_charpoly_eq_X_pow, Matrix.charpoly_map, Polynomial.ext_iff]
  have hEval (a : α) : (Polynomial.X ^ Fintype.card (β a) : Polynomial S) =
      (Polynomial.X ^ Fintype.card (β a) : Polynomial (MvPolynomial (Σ i, β i) R)).map (eval₂Hom f d) :=
    by simp
  simp only [hEval, Polynomial.coeff_map]
  exact Prod.forall

section FreeCoordinates

variable (K ζ : Type*) [Field K] [Fintype ζ] [Fintype α]

/-- The coefficient ring for the block equations, with additional affine
coordinates indexed by `ζ`. -/
abbrev BlockOffDiagonalRing (β : α → Type*) := MvPolynomial (ζ ⊕ (Σ a, OffDiagonal (β a))) K

/-- The off-diagonal coordinate of a selected block. -/
abbrev blockOffDiagonalCoordinate (a : α) (i : OffDiagonal (β a)) : BlockOffDiagonalRing K ζ β :=
  X (Sum.inr ⟨a, i⟩)

/-- The simultaneous matrix nilpotence conditions, with free coordinates,
have dimension at most the number of free plus off-diagonal coordinates. -/
theorem ringKrullDim_blockNilpotent_with_free_le :
    ringKrullDim (BlockNilpotentRing (blockOffDiagonalCoordinate (β := β) K ζ)) ≤
      (Fintype.card ζ + ∑ a, (Fintype.card (β a) * Fintype.card (β a) - Fintype.card (β a)) : ℕ) := by
  let A := BlockOffDiagonalRing K ζ β
  let B := BlockNilpotentRing (blockOffDiagonalCoordinate (β := β) K ζ)
  let hFinite : Module.Finite A B := blockNilpotent_finite _
  apply (ringKrullDim_le_of_integral_algebra A B).trans
  simp [A, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma, card_offDiagonal]

end FreeCoordinates

end QtSelection.Geometry.Punctual
