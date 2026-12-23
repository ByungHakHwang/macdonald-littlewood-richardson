import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.HaimanLabelInvariants

/-!
# The ordered fibre at a field-valued Ferrers chart point

The chart homomorphism is explicit, so two points of the same chart can
have independently chosen coefficients in the same ground field.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

variable {K : Type u} [Field K] {n : ℕ} {D : FerrersIndex.{u} n}

local notation "Chart" => CoordinateRing K (ferrersWords D)

/-- The actual ordered fibre algebra at a specified field-valued chart point. -/
abbrev orderedRingAtChartPoint (p : Chart →ₐ[K] K) :=
  @orderedChartFiberRing K _ n D K _ p.toRingHom.toAlgebra

variable [CharZero K]

variable [IsAlgClosed K]

end QtSelection.Geometry.MonomialChart.Atlas
