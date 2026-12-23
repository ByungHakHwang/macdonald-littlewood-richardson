import QtSelection.Geometry.Character.IsospectralFlatCoefficientDescent
import QtSelection.Geometry.Character.MonomialFiberCoefficientExtension
import QtSelection.Geometry.Character.MonomialFiberTraceBaseChange

/-!
# Haiman's fibre characteristic after coefficient extension

Flatness descends to the rational-function coefficient field. The geometric
monomial-fibre character then extends back through the actual ordered fibre
algebra comparison.
-/

noncomputable section

open AlgebraicGeometry

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas QtSelection.Macdonald

variable (K : Type) [Field K] [CharZero K] [Infinite K]

/-- Over any field carrying the rational-function parameters, flatness over that field implies
that the Frobenius coordinates of the actual monomial fibre are the images of the modified
Macdonald coordinates. -/
theorem monomialIsospectralFiberFrobeniusCoordinates_eq_mapped_modifiedMacdonaldCoords_of_flat
    (D : YoungDiagram) (hD : 0 < D.card) [Flat (isospectralToHilbert K hD)]
    (l : QTField →+* K) {N : ℕ} (hN : D.card ≤ N)
    (a b : Kˣ) (ha : (a : K) = l qParameter) (hb : (b : K) = l tParameter⁻¹) :
    monomialIsospectralFiberFrobeniusCoordinates K D hD (a : K) (b : K) =
      fun r ↦ l (modifiedMacdonaldCoords hN (D.toPartition rfl) r) := by
  let : Algebra QTField K := l.toAlgebra
  let : Flat (isospectralToHilbert QTField hD) :=
    isospectralToHilbert_flat_of_coefficientExtension QTField K hD
  exact monomialIsospectralFiberFrobeniusCoordinates_eq_mapped_modifiedMacdonaldCoords_of_baseChange
    K D hD (Equiv.refl _) (monomialIsospectralFiberCoefficientEquiv QTField D K hD)
    (monomialIsospectralFiberCoefficientEquiv_coordinate QTField D K hD) a b ha hb hN

end QtSelection.Geometry.Character
