import QtSelection.Geometry.Punctual.OrderedAxisDimension
import QtSelection.Geometry.Punctual.AffineMatchingPullback
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberCoordinates

/-!
# The global axis-zero locus of the isospectral Hilbert scheme
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Punctual

universe u

noncomputable section

variable (K : Type u) [Field K] {n : ℕ}

local notation "Ordered" => OrderedCoordinateRing K n

/-- The ideal of ordered configurations on the chosen coordinate axis. -/
def orderedAxisIdeal (axis : Bool) : Ideal Ordered :=
  Ideal.span (Set.range (fun i : OrderedLabel.{u} n ↦
    (MvPolynomial.X (i, axis) : Ordered)))

/-- The coordinate-axis configurations as a closed subscheme of ordered points. -/
abbrev orderedAxisInclusion (axis : Bool) :
    Spec (CommRingCat.of (Ordered ⧸ orderedAxisIdeal (n := n) K axis)) ⟶ orderedPointSpace K n :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (orderedAxisIdeal K axis)))

variable [Algebra ℚ K] (hn : 0 < n) (axis : Bool)

local notation "ord" => isospectralToOrderedPoints K hn
local notation "axisMap" => orderedAxisInclusion (n := n) K axis

/-- The actual isospectral scheme cut out by all the chosen axis coordinates. -/
abbrev isospectralAxisLocus : Scheme.{u} := pullback ord axisMap

local notation "AxisLocus" => isospectralAxisLocus K hn axis

variable (D : FerrersIndex.{u} n)


end

end QtSelection.Geometry.MonomialChart.Atlas
