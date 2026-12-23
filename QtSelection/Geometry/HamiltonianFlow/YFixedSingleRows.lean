import QtSelection.Geometry.HamiltonianFlow.YFixedRowIdeal
import QtSelection.Geometry.MonomialChart.Representable.AffineFamily

/-!
# Actual row charts along vertically fixed points of the union graph
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart MonomialChart.Atlas MonomialChart.Representable RowPolynomials


section Single

variable {n : ℕ} (D : FerrersIndex n)

local notation "W" => ferrersWords D
local notation "μ" => D.down.val

/-- The row polynomials at a vertically fixed Ferrers point. -/
def fixedChartRows (e : CoordinateRing ℂ W →ₐ[ℂ] ℂ)
    (hf : ∀ t : ℂˣ, e.comp (chartScale ℂ W 1 t) = e) : RowPolynomials ℂ ((μ).colLen 0) :=
  rowPolynomialsOfFixedChart D (pointOfHom e) (matrixPoint_ideal_yStable_of_chartFixed e hf)

/-- The normalized row chart has the actual Ferrers diagram. -/
theorem fixedChartRows_degreeDiagram (e : CoordinateRing ℂ W →ₐ[ℂ] ℂ)
    (hf : ∀ t : ℂˣ, e.comp (chartScale ℂ W 1 t) = e) : (fixedChartRows D e hf).degreeDiagram = μ :=
  rowPolynomialsOfFixedChart_degreeDiagram D _ _

/-- The normalized row chart has the length of its Ferrers chart. -/
theorem fixedChartRows_length (e : CoordinateRing ℂ W →ₐ[ℂ] ℂ)
    (hf : ∀ t : ℂˣ, e.comp (chartScale ℂ W 1 t) = e) : (fixedChartRows D e hf).length = n := by
  have hCard : (fixedChartRows D e hf).degreeDiagram.card = n :=
    (congrArg YoungDiagram.card (fixedChartRows_degreeDiagram D e hf)).trans D.down.property
  exact ((fixedChartRows D e hf).card_degreeDiagram).symm.trans hCard

/-- The actual affine family agrees with the normalized row chart. -/
theorem chartAffineFamily_eq_fixedChartRows (e : CoordinateRing ℂ W →ₐ[ℂ] ℂ)
    (hf : ∀ t : ℂˣ, e.comp (chartScale ℂ W 1 t) = e) :
    chartAffineFamily (n := n) e (by simp only [Fintype.card_ulift, Fintype.card_fin]) = (fixedChartRows D e hf).namedFamily (fixedChartRows_length D e hf) := by
  apply AffineFamily.ext
  exact (rowPolynomialsOfFixedChart_namedIdeal D (pointOfHom e)
    (matrixPoint_ideal_yStable_of_chartFixed e hf)).symm

end Single

end QtSelection.Geometry.HamiltonianFlow
