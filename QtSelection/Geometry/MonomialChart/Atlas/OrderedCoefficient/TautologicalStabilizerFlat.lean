import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalStabilizer
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalAveraging

/-!
# Averaging on the reduced chart stabilizer

Over a rational base, averaging splits the invariant subalgebra as a
module. Finiteness and flatness therefore pass from the ordered chart to its
stabilizer invariants.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

/-- The subgroup of label permutations fixing the specified label. -/
def orderedChartLabelStabilizer {n : ℕ} (i : OrderedLabel.{u} n) : Subgroup (Equiv.Perm (OrderedLabel.{u} n)) :=
  MulAction.stabilizer _ i

instance orderedChartLabelStabilizer_fintype {n : ℕ} (i : OrderedLabel.{u} n) :
    Fintype (orderedChartLabelStabilizer i) := Fintype.ofFinite _

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "ReducedRing" => reducedOrderedChartRing S D

/-- The action by relabelling restricted to the subgroup fixing a label. -/
def reducedOrderedChartStabilizerAction (hn : 0 < n) (i : OrderedLabel.{u} n) :
    orderedChartLabelStabilizer i →* (ReducedRing →ₐ[ChartRing] ReducedRing) where
  toFun σ := reducedOrderedChartRelabel S D σ.val
  map_one' := reducedOrderedChartRelabel_one S D hn
  map_mul' σ τ := reducedOrderedChartRelabel_mul S D hn σ.val τ.val

/-- The stabilizer order is a unit on a chart over a rational algebra. -/
theorem orderedChartLabelStabilizer_card_isUnit (i : OrderedLabel.{u} n) :
    IsUnit (Fintype.card (orderedChartLabelStabilizer i) : ChartRing) := by
  have h : IsUnit (Fintype.card (orderedChartLabelStabilizer i) : ℚ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero))
  simpa only [map_natCast] using h.map ((algebraMap S ChartRing).comp (algebraMap ℚ S))

/-- The average over the stabilizer, with values in its invariants. -/
def reducedOrderedChartStabilizerAverage (hn : 0 < n) (i : OrderedLabel.{u} n) :
    ReducedRing →ₗ[ChartRing] reducedOrderedChartStabilizerSubalgebra S D i :=
  averagingRetraction (reducedOrderedChartStabilizerAction S D hn i)
    (orderedChartLabelStabilizer_card_isUnit S D i)

/-- Averaging retracts the inclusion of the stabilizer invariants. -/
theorem reducedOrderedChartStabilizerAverage_leftInverse (hn : 0 < n) (i : OrderedLabel.{u} n) :
    Function.LeftInverse (reducedOrderedChartStabilizerAverage S D hn i)
      (reducedOrderedChartStabilizerSubalgebra S D i).val :=
  averagingRetraction_leftInverse (reducedOrderedChartStabilizerAction S D hn i)
    (orderedChartLabelStabilizer_card_isUnit S D i)

end QtSelection.Geometry.MonomialChart.Atlas
