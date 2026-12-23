import QtSelection.Geometry.QuadraticChart

/-!
# The overlap of the two quadratic plane charts

When the coefficient of `x` in `y` is a unit, changing generators from
`1, x` to `1, y` gives an explicit transformation of the four parameters.
The result identifies the plane ideals under the exchange of coordinates.
-/

noncomputable section

namespace QtSelection.Geometry.QuadraticChart

open MvPolynomial

variable {R : Type*} [CommRing R]

private def swapVar : PlaneVar → PlaneVar
  | .x => .y
  | .y => .x

/-- Swap the coordinate variables of the plane. -/
def swapXY (R : Type*) [CommRing R] : Plane (R := R) →ₐ[R] Plane (R := R) :=
  rename swapVar

@[simp] theorem swapXY_X_x : swapXY R (X .x) = X .y := by simp [swapXY, swapVar]
@[simp] theorem swapXY_X_y : swapXY R (X .y) = X .x := by simp [swapXY, swapVar]

theorem swapXY_comp : (swapXY R).comp (swapXY R) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i <;> simp

end QtSelection.Geometry.QuadraticChart
