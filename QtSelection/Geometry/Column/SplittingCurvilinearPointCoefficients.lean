import QtSelection.Geometry.Column.SplittingCurvilinearCycle
import QtSelection.Geometry.Column.SplittingCurvilinearRelations

/-!
# Coefficient evaluation at a curvilinear column-chart point
-/

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Representable

universe u

variable {n : ℕ} (hn : 0 < n)
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra S R]

/-- The universal horizontal coefficients evaluate to the prescribed list. -/
theorem curvilinearColumnPolynomialPoint_apply_horizontal (a b : Fin n → R) (i : Fin n) :
    curvilinearColumnPolynomialPoint (S := S) hn a b (curvilinearColumnHorizontalCoefficients S hn i) = a i := by
  have hx := curvilinearColumnPolynomialPoint_x_first hn (S := S) a b i
  rw [← AlgHom.comp_id (curvilinearColumnPolynomialPoint (S := S) hn a b), pointOfHom_comp] at hx
  exact hx

/-- The universal vertical coefficients evaluate to the prescribed monic-relation list. -/
theorem curvilinearColumnPolynomialPoint_apply_vertical (a b : Fin n → R) (i : Fin n) :
    curvilinearColumnPolynomialPoint (S := S) hn a b (curvilinearColumnVerticalCoefficients S hn i) = b i := by
  have hy := curvilinearColumnPolynomialPoint_neg_y_last hn (S := S) a b i
  rw [← AlgHom.comp_id (curvilinearColumnPolynomialPoint (S := S) hn a b), pointOfHom_comp] at hy
  rw [curvilinearColumnVerticalCoefficients, map_neg]
  exact hy

end QtSelection.Geometry.Column
