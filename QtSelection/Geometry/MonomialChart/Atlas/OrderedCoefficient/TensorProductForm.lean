import QtSelection.Geometry.DeterminantLaw.FormEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TensorAction

/-!
# Tensor evaluation of the ordered characteristic form

Each ordered linear factor becomes the characteristic matrix of the pencil
in its own slot. Their product gives the tensor of the characteristic matrices.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open DeterminantLaw

universe u v w

variable (S : Type u) [CommRing S] {R : Type w} [CommRing R] [Algebra S R]
variable {n : ℕ} {ι : Type v} [Fintype ι] [DecidableEq ι]

private theorem charmatrix_pencil_eq (x y : Matrix ι ι R) :
    (CycleForm.pencil x y).charmatrix = Matrix.scalar ι Polynomial.X -
      ((Polynomial.C (MvPolynomial.X false) : Polynomial (MvPolynomial Bool R)) •
          x.map (Polynomial.C.comp MvPolynomial.C) +
       (Polynomial.C (MvPolynomial.X true) : Polynomial (MvPolynomial Bool R)) •
          y.map (Polynomial.C.comp MvPolynomial.C)) := by
  unfold Matrix.charmatrix
  congr 1
  ext a b
  simp [CycleForm.pencil, Matrix.smul_apply, smul_eq_mul]

private theorem slotMatrix_scalar {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommRing R] (i : κ) (a : R) :
    slotMatrix i (Matrix.scalar ι a) = Matrix.scalar (κ → ι) a := by
  have h := (slotMatrixAlgHom i : Matrix ι ι R →ₐ[R] Matrix (κ → ι) (κ → ι) R).commutes a
  change slotMatrix i (Matrix.scalar ι ((algebraMap R R) a)) =
    Matrix.scalar (κ → ι) ((algebraMap R R) a) at h
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using h

private theorem pencilEvaluation_orderedFactor (x y : Matrix ι ι R) (hxy : Commute x y)
    (i : OrderedLabel.{u} n) :
    pencilEvaluation (orderedTensorAction S x y hxy).toRingHom
        (Polynomial.X - Polynomial.C (CycleForm.linearForm (universalOrderedPoint S i))) =
      slotMatrix i (CycleForm.pencil x y).charmatrix := by
  rw [map_sub, pencilEvaluation_X, universalOrderedPoint, pencilEvaluation_C_linearForm]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, orderedTensorAction_X]
  change Matrix.scalar _ Polynomial.X -
    ((Polynomial.C (MvPolynomial.X false) : Polynomial (MvPolynomial Bool R)) •
        (slotMatrix i x).map (Polynomial.C.comp MvPolynomial.C) +
     (Polynomial.C (MvPolynomial.X true) : Polynomial (MvPolynomial Bool R)) •
        (slotMatrix i y).map (Polynomial.C.comp MvPolynomial.C)) = _
  rw [slotMatrix_map, slotMatrix_map, charmatrix_pencil_eq]
  change _ = slotMatrixRingHom i (_ - _)
  rw [map_sub]
  simp only [slotMatrixRingHom_apply, slotMatrix_scalar, slotMatrix_add, slotMatrix_smul]

/-- The tensor action evaluates the ordered characteristic form as the tensor
of the pencil characteristic matrix in every slot. -/
theorem pencilEvaluation_orderedPointForm (x y : Matrix ι ι R) (hxy : Commute x y) (n : ℕ) :
    pencilEvaluation (orderedTensorAction (n := n) S x y hxy).toRingHom
        (orderedPointForm (universalOrderedPoint S)) =
      tensorMatrix (fun _ : OrderedLabel.{u} n ↦ (CycleForm.pencil x y).charmatrix) := by
  let factor (i : OrderedLabel.{u} n) :=
    Polynomial.X - Polynomial.C (CycleForm.linearForm (universalOrderedPoint S i))
  let eval := pencilEvaluation (orderedTensorAction (n := n) S x y hxy).toRingHom
  have hForm : orderedPointForm (universalOrderedPoint (n := n) S) = ∏ i, factor i :=
    (orderedPointForm_eq_diagonal _).trans (CycleForm.form_diagonal _ _)
  refine (congrArg eval (hForm.trans (Finset.noncommProd_eq_prod Finset.univ factor).symm)).trans ?_
  refine (Finset.map_noncommProd Finset.univ factor (fun _ _ _ _ _ ↦ Commute.all _ _) eval).trans ?_
  rw [← noncommProd_univ_slotMatrix]
  exact Finset.noncommProd_congr rfl (fun i _ ↦ pencilEvaluation_orderedFactor S x y hxy i)
    (fun i _ j _ _ ↦ (Commute.all (factor i) (factor j)).map eval)

end QtSelection.Geometry.MonomialChart.Atlas
