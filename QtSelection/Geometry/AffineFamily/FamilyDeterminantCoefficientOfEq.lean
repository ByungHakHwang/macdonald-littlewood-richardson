import QtSelection.Geometry.AffineFamily.ResidualKernelTensor
import QtSelection.Geometry.Canonical.SmoothClosedImmersionAdjunctionNaturality

/-!
# Coefficients of the determinant of a reclassified affine family
-/

noncomputable section

open QtSelection.Algebra

namespace QtSelection.Geometry.AffineFamily


variable {σ R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
  {n : ℕ} (Q : AffineFamily σ R n) (Q' : AffineFamily σ T n)
  (hQ : Q.baseChange (algebraMap R T) = Q')

local notation "B" => MvPolynomial σ R ⧸ Q.ideal
local notation "B'" => MvPolynomial σ T ⧸ Q'.ideal

/-- The polynomial quotient coefficient map into an independently classified family. -/
def familyQuotientCoefficientMapOfEq : B →ₗ[R] B' := by
  subst Q'
  exact familyQuotientCoefficientMap (T := T) Q

theorem familyQuotientCoefficientMapOfEq_isBaseChange :
    IsBaseChange T (familyQuotientCoefficientMapOfEq Q Q' hQ) := by
  subst Q'
  exact familyQuotientCoefficientMap_isBaseChange T Q

@[simp]
theorem familyQuotientCoefficientMapOfEq_mk (p : MvPolynomial σ R) :
    familyQuotientCoefficientMapOfEq Q Q' hQ (Ideal.Quotient.mk Q.ideal p) =
      Ideal.Quotient.mk Q'.ideal (MvPolynomial.map (algebraMap R T) p) := by
  subst Q'
  exact familyQuotientCoefficientMap_mk Q p

/-- The coefficient map on the determinant of the coordinate quotient. -/
def familyDeterminantCoefficientMapOfEq : (⋀[R]^n B) →ₗ[R] (⋀[T]^n B') :=
  exteriorCoefficientMap (A := T) n (familyQuotientCoefficientMapOfEq Q Q' hQ)

theorem familyDeterminantCoefficientMapOfEq_isBaseChange :
    IsBaseChange T (familyDeterminantCoefficientMapOfEq Q Q' hQ) :=
  exteriorCoefficientMap_isBaseChange (familyQuotientCoefficientMapOfEq_isBaseChange Q Q' hQ) n

/-- A polynomial wedge in the determinant is transported coefficientwise. -/
theorem familyDeterminantCoefficientMapOfEq_ιMulti_polynomial (v : Fin n → MvPolynomial σ R) :
    familyDeterminantCoefficientMapOfEq Q Q' hQ
      (exteriorPower.ιMulti R n (fun i ↦ Ideal.Quotient.mk Q.ideal (v i))) =
    exteriorPower.ιMulti T n (fun i ↦ Ideal.Quotient.mk Q'.ideal (MvPolynomial.map (algebraMap R T) (v i))) := by
  rw [familyDeterminantCoefficientMapOfEq, exteriorCoefficientMap_ιMulti]
  congr 1
  funext i
  exact familyQuotientCoefficientMapOfEq_mk Q Q' hQ (v i)

end QtSelection.Geometry.AffineFamily
