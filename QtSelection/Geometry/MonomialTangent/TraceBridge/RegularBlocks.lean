import QtSelection.Geometry.MonomialTangent.TraceBridge.RegularGauge
import QtSelection.Geometry.IdealTangent.DisjointUnion

/-!
# Additivity of the regular trace form on block-diagonal matrices
-/

noncomputable section

namespace QtSelection.Geometry.TraceBridge

open Matrix ExteriorAlgebra

variable (S : Type*) {R ι κ : Type*} [CommRing S] [CommRing R] [Algebra S R]
variable [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
private theorem matrixExteriorDerivative_fromBlocks (x : Matrix ι ι R) (y : Matrix κ κ R) :
    matrixExteriorDerivative (KaehlerDifferential.D S R) (fromBlocks x 0 0 y) =
      fromBlocks (matrixExteriorDerivative (KaehlerDifferential.D S R) x) 0 0
        (matrixExteriorDerivative (KaehlerDifferential.D S R) y) := by
  ext (i | i) (j | j) <;> simp [matrixExteriorDerivative]

/-- On a direct sum of two pairs the regular trace form is the sum of the two traces. -/
theorem kaehlerTwoForm_fromBlocks (x₁ y₁ : Matrix ι ι R) (x₂ y₂ : Matrix κ κ R) :
    kaehlerTwoForm S (fromBlocks x₁ 0 0 x₂) (fromBlocks y₁ 0 0 y₂) =
      kaehlerTwoForm S x₁ y₁ + kaehlerTwoForm S x₂ y₂ := by
  apply Subtype.ext
  simp only [kaehlerTwoForm, kaehlerTraceForm, Submodule.coe_add, matrixExteriorDerivative_fromBlocks,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

/-- Renaming the indices of a pair of matrices preserves its regular trace form. -/
theorem kaehlerTwoForm_reindex [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (x y : Matrix ι ι R) :
    kaehlerTwoForm S (reindex e e x) (reindex e e y) = kaehlerTwoForm S x y := by
  apply Subtype.ext
  let dx := matrixExteriorDerivative (KaehlerDifferential.D S R) x
  let dy := matrixExteriorDerivative (KaehlerDifferential.D S R) y
  change (reindex e e dx * reindex e e dy).trace = (dx * dy).trace
  rw [← show reindex e e (dx * dy) = reindex e e dx * reindex e e dy from
    (Matrix.reindexRingEquiv _ e).map_mul dx dy]
  exact e.symm.sum_comp (fun i ↦ (dx * dy) i i)

/-- The regular form is additive for multiplication in the Chinese remainder
frame of two comaximal quotients. -/
theorem kaehlerTwoForm_leftMulMatrix_disjointUnionBasis {A : Type*}
    [CommRing A] [Algebra R A] [DecidableEq ι] [DecidableEq κ]
    {I J : Ideal A} (h : IsCoprime I J)
    (bI : Module.Basis ι R (A ⧸ I)) (bJ : Module.Basis κ R (A ⧸ J)) (x y : A) :
    kaehlerTwoForm S
      (Algebra.leftMulMatrix (disjointUnionBasis h bI bJ) (Ideal.Quotient.mk (I ⊓ J) x))
      (Algebra.leftMulMatrix (disjointUnionBasis h bI bJ) (Ideal.Quotient.mk (I ⊓ J) y)) =
    kaehlerTwoForm S (Algebra.leftMulMatrix bI (Ideal.Quotient.mk I x))
      (Algebra.leftMulMatrix bI (Ideal.Quotient.mk I y)) +
    kaehlerTwoForm S (Algebra.leftMulMatrix bJ (Ideal.Quotient.mk J x))
      (Algebra.leftMulMatrix bJ (Ideal.Quotient.mk J y)) := by
  rw [leftMulMatrix_disjointUnionBasis, leftMulMatrix_disjointUnionBasis, kaehlerTwoForm_fromBlocks]

end QtSelection.Geometry.TraceBridge
