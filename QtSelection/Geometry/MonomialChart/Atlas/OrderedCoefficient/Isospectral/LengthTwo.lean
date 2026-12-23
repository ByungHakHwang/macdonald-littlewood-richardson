import QtSelection.Geometry.Column.LengthTwoClassification
import QtSelection.Geometry.Column.SplittingCurvilinearRowPairing
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FiniteFreeCover

/-!
# Finite freeness and perfect alternation at length two

The row and column exhaust the Ferrers chart cover of the plane Hilbert
scheme at length two. Their actual ordered algebras give the rank and pairing
throughout the cover.
-/

noncomputable section

open AlgebraicGeometry

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QtSelection.Geometry.Column

variable (S : Type u) [CommRing S] [IsDomain S] (D : FerrersIndex.{u} 2)

local notation "positiveTwo" => (show 0 < 2 by decide)
local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "OrderedRing" => reducedOrderedChartRing S D

/-- Each algebra above the Ferrers cover at length two is free. -/
theorem lengthTwoReducedOrderedChart_free : Module.Free ChartRing OrderedRing := by
  rcases ferrersIndex_two_column_or_row D with rfl | rfl
  · exact curvilinearReducedChart_free S positiveTwo
  · exact curvilinearRowReducedChart_free S positiveTwo

/-- The perfect descended pairing at length two persists under every base change of a chart. -/
theorem lengthTwoReducedOrderedChart_alternate_pairing_baseChange (T : Type*)
    [CommRing T] [Algebra ChartRing T] (a : OrderedRing →ₗ[ChartRing] ChartRing)
    (ha : a.comp (orderedChartTautologicalQuotientAlgHom S D positiveTwo).toLinearMap =
      orderedChartAlternate S D) :
    Function.Bijective (splittingProductPairing (Module.Dual.baseChange T a)) := by
  rcases ferrersIndex_two_column_or_row D with rfl | rfl
  · exact curvilinearReducedChart_alternate_pairing_baseChange S positiveTwo T a ha
  · exact curvilinearRowReducedChart_alternate_pairing_baseChange S positiveTwo T a ha

variable [Algebra ℚ S]

/-- The actual length-two isospectral projection is flat over the full Hilbert scheme. -/
theorem lengthTwoIsospectralToHilbert_flat : Flat (isospectralToHilbert S positiveTwo) :=
  isospectralToHilbert_flat_of_orderedChart_free S positiveTwo (lengthTwoReducedOrderedChart_free S)

end QtSelection.Geometry.MonomialChart.Atlas
