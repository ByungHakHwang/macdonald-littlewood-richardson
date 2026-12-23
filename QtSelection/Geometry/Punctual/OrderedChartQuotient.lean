import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiber

/-!
# Coefficient quotients of actual ordered chart algebras
-/

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable (K : Type u) [CommRing K] {n : ℕ} (D : FerrersIndex.{u} n)
variable (R : Type u) [CommRing R] [Algebra (CoordinateRing K (ferrersWords D)) R]
variable (I : Ideal R)

local notation "Chart" => CoordinateRing K (ferrersWords D)
local notation "Red" => reducedOrderedChartRing K D
local notation "Fibre" => orderedChartFiberRing K D R

/-- Taking the ordered chart after quotienting the coefficients agrees with
quotienting its ordered algebra by the extended coefficient ideal. -/
def orderedChartFiberQuotientEquiv : orderedChartFiberRing K D (R ⧸ I) ≃ₐ[R]
    (Fibre ⧸ I.map (algebraMap R Fibre)) :=
  quotientTensorEquiv (R := Chart) R Red R I

/-- The coefficient-quotient comparison retains each ordered label coordinate. -/
@[simp]
theorem orderedChartFiberQuotientEquiv_coordinate (i : OrderedLabel.{u} n × Bool) :
    orderedChartFiberQuotientEquiv K D R I (orderedChartFiberCoordinate K D (R ⧸ I) i) =
      Ideal.Quotient.mk (I.map (algebraMap R Fibre)) (orderedChartFiberCoordinate K D R i) := by
  rfl

end QtSelection.Geometry.MonomialChart.Atlas
