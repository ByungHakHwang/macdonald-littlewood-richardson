import QtSelection.Geometry.CycleForm
import QtSelection.Geometry.MonomialChart.Representable.Transition

/-!
# The universal cycle form on a monomial chart

Taking the determinant of the coordinate pencil commutes with evaluation of
the chart ring. On an overlap both matrix points describe the same quotient
algebra, so their characteristic forms agree in the localized ring.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Representable

open QuadraticChart (Plane PlaneVar)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R T : Type*} [CommRing R] [CommRing T] {w v : ι → ℕ × ℕ}

namespace MatrixPoint

/-- The characteristic form of the two chart coordinate matrices. -/
def cycleForm (P : MatrixPoint R w) : Polynomial (MvPolynomial Bool R) :=
  CycleForm.form P.x P.y

theorem cycleForm_map (P : MatrixPoint R w) (f : R →+* T) :
    (P.map f).cycleForm = P.cycleForm.map (MvPolynomial.map f) :=
  CycleForm.form_map f P.x P.y

private theorem leftMulMatrix_quotientBasis (P : MatrixPoint R w) (f : Plane (R := R)) :
    Algebra.leftMulMatrix P.toOperators.quotientBasis (Ideal.Quotient.mk P.toOperators.ideal f) =
      LinearMap.toMatrixAlgEquiv' (P.toOperators.evaluate f) := by
  let D := P.toOperators
  apply Matrix.ext
  intro i j
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrixAlgEquiv'_apply]
  change (D.quotientEquiv (Ideal.Quotient.mk D.ideal f * D.quotientBasis j)) i = _
  rw [Operators.quotientEquiv_mul, Operators.quotientAction_mk, Operators.quotientBasis,
    Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]

/-- The characteristic form in the given monomial basis is the regular representation form. -/
theorem cycleForm_eq_quotient (P : MatrixPoint R w) :
    P.cycleForm = CycleForm.formOfAlgebra P.toOperators.quotientBasis
      (Ideal.Quotient.mk P.toOperators.ideal (MvPolynomial.X .x))
      (Ideal.Quotient.mk P.toOperators.ideal (MvPolynomial.X .y)) := by
  unfold cycleForm CycleForm.formOfAlgebra
  simp only [leftMulMatrix_quotientBasis, Operators.evaluate_x, Operators.evaluate_y]
  change CycleForm.form P.x P.y = CycleForm.form
    (LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' P.x))
    (LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' P.y))
  rw [LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv', LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']

private theorem quotientCycleForm_eq {I J : Ideal (Plane (R := R))} (h : I = J)
    (B : Module.Basis ι R (Plane (R := R) ⧸ I))
    (D : Module.Basis ι R (Plane (R := R) ⧸ J)) :
    CycleForm.formOfAlgebra B (Ideal.Quotient.mk I (MvPolynomial.X .x))
        (Ideal.Quotient.mk I (MvPolynomial.X .y)) =
      CycleForm.formOfAlgebra D (Ideal.Quotient.mk J (MvPolynomial.X .x))
        (Ideal.Quotient.mk J (MvPolynomial.X .y)) := by
  subst J
  exact CycleForm.formOfAlgebra_eq B D _ _

/-- Re-expressing the same quotient in a different monomial basis preserves its cycle form. -/
theorem cycleForm_eq_of_ideal_eq (P : MatrixPoint R w) (Q : MatrixPoint R v)
    (h : P.toOperators.ideal = Q.toOperators.ideal) : P.cycleForm = Q.cycleForm := by
  rw [P.cycleForm_eq_quotient, Q.cycleForm_eq_quotient]
  exact quotientCycleForm_eq h _ _

end MatrixPoint

variable {S : Type*} [CommRing S]

/-- The universal characteristic form over the coordinate ring of a monomial chart. -/
def universalCycleForm (S : Type*) [CommRing S] (w : ι → ℕ × ℕ) :
    Polynomial (MvPolynomial Bool (CoordinateRing S w)) :=
  (pointOfHom (AlgHom.id S (CoordinateRing S w))).cycleForm

variable [Algebra S R]

/-- Specializing the chart specializes every coefficient of its universal cycle form. -/
theorem eval_universalCycleForm (f : CoordinateRing S w →ₐ[S] R) :
    (universalCycleForm S w).map (MvPolynomial.map f.toRingHom) = (pointOfHom f).cycleForm := by
  have h := pointOfHom_comp f (AlgHom.id S (CoordinateRing S w))
  rw [AlgHom.comp_id] at h
  rw [universalCycleForm, ← MatrixPoint.cycleForm_map, h]

/-- The two universal forms restrict to the same form on the overlap. -/
theorem universalCycleForm_overlap (S : Type*) [CommRing S] (w v : ι → ℕ × ℕ) :
    (universalCycleForm S w).map (MvPolynomial.map (overlapInclusion S w v).toRingHom) =
      (universalCycleForm S v).map (MvPolynomial.map (otherChartOnOverlap S w v).toRingHom) := by
  rw [eval_universalCycleForm, eval_universalCycleForm]
  exact MatrixPoint.cycleForm_eq_of_ideal_eq _ _ (otherChartOnOverlap_ideal S w v).symm

end QtSelection.Geometry.MonomialChart.Representable
