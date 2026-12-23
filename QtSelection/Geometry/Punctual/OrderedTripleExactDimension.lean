import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedTripleLowerDimension
import QtSelection.Geometry.Punctual.OrderedTripleDimension

/-!
# Dimension of the ordered union triple
-/

open AlgebraicGeometry

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

/-- The actual ordered union triple has dimension twice the total length. -/
theorem orderedUnionTriple_topologicalKrullDim (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m) :
    topologicalKrullDim (orderedUnionTriple K hn hm h) = ((2 * (n + m) : ℕ) : WithBot ℕ∞) :=
  le_antisymm (orderedUnionTriple_topologicalKrullDim_le K hn hm h)
    (orderedUnionTriple_topologicalKrullDim_ge K hn hm h)

end QtSelection.Geometry.MonomialChart.Atlas
