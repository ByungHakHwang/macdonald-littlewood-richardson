import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Generation
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TensorProductForm
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TensorScalar

/-!
# Characteristic-form coefficients of the tensor scalar homomorphism

The ordered product of the pencil factors acts on the alternating tensor
by the determinant of the original pencil. Reading the coefficients gives
the characteristic-form values of the invariant algebra homomorphism.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.MonomialChart.Atlas

open DeterminantLaw

private theorem pencilEvaluation_orientation_coeff {B R ι : Type*} [CommRing B] [CommRing R]
    [Fintype ι] [DecidableEq ι] (f : B →+* Matrix (ι → ι) (ι → ι) R)
    (p : Polynomial (MvPolynomial Bool B)) (k : ℕ) (d : Bool →₀ ℕ) :
    ((((pencilEvaluation f p) *ᵥ alternatingVector (Polynomial (MvPolynomial Bool R))) id).coeff k).coeff d =
      (f ((p.coeff k).coeff d) *ᵥ alternatingVector R) id := by
  let c : R →+* Polynomial (MvPolynomial Bool R) := Polynomial.C.comp MvPolynomial.C
  rw [alternatingVector_map R c]
  exact pencilEvaluation_mulVec_coeff_coeff f p (alternatingVector R) id k d

universe u

variable (S : Type u) [CommRing S] {R : Type u} [CommRing R] [Algebra S R] {n : ℕ}
variable (x y : Matrix (OrderedLabel.{u} n) (OrderedLabel.{u} n) R) (hxy : Commute x y)

private theorem tensorPencil_alternatingEntry :
    (pencilEvaluation (orderedTensorAction S x y hxy).toRingHom
        (orderedPointForm (universalOrderedPoint S)) *ᵥ
      alternatingVector (Polynomial (MvPolynomial Bool R))) id = CycleForm.form x y := by
  rw [pencilEvaluation_orderedPointForm]
  exact alternatingVector_det _ _

/-- The invariant evaluation has precisely the characteristic-form coefficients of the two matrices. -/
theorem orderedTensorScalar_comp_invariantCycleCoefficientHom [Algebra ℚ R] :
    (orderedTensorScalar S x y hxy).comp (invariantCycleCoefficientHom S n) =
      MvPolynomial.aeval (fun p ↦ cycleCoefficient p (CycleForm.form x y)) := by
  apply MvPolynomial.algHom_ext
  intro p
  change (orderedTensorScalar S x y hxy (invariantCycleCoefficientHom S n (MvPolynomial.X p))) = _
  rw [MvPolynomial.aeval_X, orderedTensorScalar_apply, ← tensorPencil_alternatingEntry S x y hxy]
  have hEval : (invariantCycleCoefficientHom S n (MvPolynomial.X p) : OrderedCoordinateRing S n) =
      cycleCoefficient p (orderedPointForm (universalOrderedPoint S)) := by
    change orderedCycleCoefficientHom S n (MvPolynomial.X p) = _
    exact MvPolynomial.aeval_X _ p
  rw [hEval]
  exact (pencilEvaluation_orientation_coeff _ _ _ _).symm

end QtSelection.Geometry.MonomialChart.Atlas
