import QtSelection.Geometry.MonomialChart.Representable
import Mathlib.LinearAlgebra.Determinant

/-!
# The determinant cutting out an overlap of monomial-basis charts

The columns of the transition matrix are the new monomial classes in the
original quotient basis. Its determinant is a unit precisely when these
classes are themselves a basis.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Representable

open QuadraticChart (Plane)
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {S R T : Type*} [CommRing S] [CommRing R] [CommRing T]
variable {exponents : ι → ℕ × ℕ}

namespace MatrixPoint

/-- The coordinates of another monomial list, as columns in the old basis. -/
def transitionMatrix (P : MatrixPoint R exponents) (other : ι → ℕ × ℕ) :
    Matrix ι ι R :=
  fun i j => ((P.x ^ (other j).1 * P.y ^ (other j).2) *ᵥ P.vector) i

theorem quotientEquiv_mk_word (P : MatrixPoint R exponents) (other : ι → ℕ × ℕ)
    (j : ι) :
    P.toOperators.quotientEquiv
      (Ideal.Quotient.mk P.toOperators.ideal (word (other j))) =
      (P.transitionMatrix other).col j := by
  rw [Operators.quotientEquiv_mk, Operators.orbit_apply, Operators.evaluate_word]
  change ((Matrix.toLinAlgEquiv' P.x) ^ (other j).1 *
    (Matrix.toLinAlgEquiv' P.y) ^ (other j).2) P.vector = _
  rw [← map_pow, ← map_pow, ← map_mul, Matrix.toLinAlgEquiv'_apply]
  rfl

/-- The second monomial basis exists precisely when the transition determinant is a unit. -/
theorem isUnit_det_iff_hasMonomialBasis (P : MatrixPoint R exponents)
    (other : ι → ℕ × ℕ) :
    IsUnit (P.transitionMatrix other).det ↔ HasMonomialBasis other P.toOperators.ideal := by
  let B := Pi.basisFun R ι
  let D := P.toOperators
  let M := P.transitionMatrix other
  constructor
  · intro h
    let e := M.toLinearEquiv B h
    refine ⟨B.map (e.trans D.quotientEquiv.symm), ?_⟩
    intro j
    apply D.quotientEquiv.injective
    rw [Module.Basis.map_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    change e (B j) = P.toOperators.quotientEquiv
      (Ideal.Quotient.mk P.toOperators.ideal (word (other j)))
    rw [P.quotientEquiv_mk_word]
    change M.toLinearEquiv (Pi.basisFun R ι) h ((Pi.basisFun R ι) j) = M.col j
    rw [Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Pi.basisFun_apply,
      Matrix.toLin'_apply, Matrix.mulVec_single_one]
  · rintro ⟨B', hB'⟩
    let B'' := B'.map D.quotientEquiv
    let e := B.equiv B'' (Equiv.refl ι)
    have hM : LinearMap.toMatrix B B e.toLinearMap = M := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      change B.repr (e (B j)) i = M i j
      rw [show e (B j) = B'' j from B.equiv_apply j B'' (Equiv.refl ι),
        show B'' j = D.quotientEquiv (B' j) from Module.Basis.map_apply _ _ _,
        hB']
      change (Pi.basisFun R ι).repr
        (P.toOperators.quotientEquiv (Ideal.Quotient.mk P.toOperators.ideal (word (other j)))) i =
          M i j
      rw [P.quotientEquiv_mk_word, Pi.basisFun_repr]
      rfl
    change IsUnit M.det
    rw [← hM]
    exact e.isUnit_det B B

theorem transitionMatrix_map (P : MatrixPoint R exponents) (f : R →+* T)
    (other : ι → ℕ × ℕ) :
    (P.map f).transitionMatrix other = (P.transitionMatrix other).map f := by
  ext i j
  change ((((P.x.map f) ^ (other j).1 * (P.y.map f) ^ (other j).2) *ᵥ
    (f ∘ P.vector)) i) = f (((P.x ^ (other j).1 * P.y ^ (other j).2) *ᵥ P.vector) i)
  rw [f.map_mulVec, Matrix.map_mul, Matrix.map_pow, Matrix.map_pow]

end MatrixPoint

/-- The element of the first chart ring inverted on the overlap with the second chart. -/
def overlapDeterminant (S : Type*) [CommRing S]
    (exponents other : ι → ℕ × ℕ) : CoordinateRing S exponents :=
  ((pointOfHom (AlgHom.id S (CoordinateRing S exponents))).transitionMatrix other).det

variable [Algebra S R]

theorem eval_overlapDeterminant (f : CoordinateRing S exponents →ₐ[S] R)
    (other : ι → ℕ × ℕ) :
    f (overlapDeterminant S exponents other) = ((pointOfHom f).transitionMatrix other).det := by
  have hf : pointOfHom f =
      (pointOfHom (AlgHom.id S (CoordinateRing S exponents))).map f.toRingHom := by
    simpa only [AlgHom.comp_id] using pointOfHom_comp f (AlgHom.id S (CoordinateRing S exponents))
  rw [hf, MatrixPoint.transitionMatrix_map]
  exact AlgHom.map_det f _

/-- A point of the first chart lies in the second chart exactly on this principal open. -/
theorem overlap_iff (f : CoordinateRing S exponents →ₐ[S] R) (other : ι → ℕ × ℕ) :
    IsUnit (f (overlapDeterminant S exponents other)) ↔
      HasMonomialBasis other (homEquivChartIdeal f).val := by
  rw [eval_overlapDeterminant]
  exact (pointOfHom f).isUnit_det_iff_hasMonomialBasis other

end QtSelection.Geometry.MonomialChart.Representable
