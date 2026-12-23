import QtSelection.Geometry.AffineFamily.CoordinateChange.Infinitesimal
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.BaseChange

/-!
# Infinitesimal coordinate changes on the actual union graph

The coordinate action over the dual numbers preserves factorization through
the union graph over the original field. The flat comparison of the two base
schemes identifies this statement with the action on the graph after extending
its coefficient ring.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped QtSelection.Geometry

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

variable {K : Type u} [Field K] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)


private instance flat_dualSpecAlgebraMap : Flat (Spec.algebraMap K (DualNumber K)) := by
  rw [Spec.algebraMap, Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

end QtSelection.Geometry.MonomialChart.Atlas
