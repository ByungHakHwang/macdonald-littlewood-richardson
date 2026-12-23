import QtSelection.Geometry.MonomialChart.Representable.Naturality

/-!
# Specialization of monomial-chart polynomial coordinates
-/

namespace QtSelection.Geometry.MonomialChart.Representable

open MvPolynomial
open QuadraticChart (Plane PlaneVar)
open scoped Matrix

variable {ι R T : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing T]
variable {w : ι → ℕ × ℕ}

namespace MatrixPoint

private theorem map_operator_apply (P : MatrixPoint R w) (f : R →+* T) (v : PlaneVar) (b : ι → R) :
    (P.map f).toOperators.operator v (f ∘ b) = f ∘ P.toOperators.operator v b := by
  funext i
  cases v
  · change ((P.x.map f) *ᵥ (f ∘ b)) i = f ((P.x *ᵥ b) i)
    exact (f.map_mulVec P.x b i).symm
  · change ((P.y.map f) *ᵥ (f ∘ b)) i = f ((P.y *ᵥ b) i)
    exact (f.map_mulVec P.y b i).symm

/-- All coordinates of a polynomial in the quotient monomial basis commute with coefficient change. -/
theorem map_orbit (P : MatrixPoint R w) (f : R →+* T) (q : Plane (R := R)) :
    (P.map f).toOperators.orbit (MvPolynomial.map f q) = f ∘ P.toOperators.orbit q := by
  refine MvPolynomial.induction_on (motive := fun p ↦
    (P.map f).toOperators.orbit (MvPolynomial.map f p) = f ∘ P.toOperators.orbit p) q ?_ ?_ ?_
  · intro c
    rw [MvPolynomial.map_C]
    simp only [C_eq_smul_one, map_smul, Operators.orbit_one]
    funext i
    change f c * f (P.vector i) = f (c * P.vector i)
    rw [map_mul]
  · intro p q hp hq
    rw [map_add, map_add, map_add, hp, hq]
    funext i
    exact (map_add f _ _).symm
  · intro p v hp
    rw [mul_comm p (X v), map_mul, MvPolynomial.map_X, Operators.orbit_X_mul, Operators.orbit_X_mul,
      hp, map_operator_apply]

end MatrixPoint

end QtSelection.Geometry.MonomialChart.Representable
