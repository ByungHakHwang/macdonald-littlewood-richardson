import QtSelection.LR.Hive.Measure.EvilTurnGeometry
import QtSelection.LR.Hive.Measure.LatticeVertexTransfers

/-!
# Radial hive slacks as native half-edge weights

The cyclic order of the radial rhombi matches the six signed directions
used by the local measure transfer relation.
-/

namespace QtSelection.LR.Hive.Fulton.UnitHexagon

open Measure Saturation

variable {n : ℕ}

/-- The signed native direction of each radial edge, read from the center. -/
def radialHalfEdge : Fin 6 → VertexHalfEdge EdgeOrientation :=
  ![(true, .horizontal), (false, .diagonal), (true, .vertical),
    (false, .horizontal), (true, .diagonal), (false, .vertical)]

theorem radialHalfEdge_bijective : Function.Bijective radialHalfEdge := by
  decide

theorem radialHalfEdge_opposite (k : Fin 6) :
    radialHalfEdge (k + 3) = (!(radialHalfEdge k).1, (radialHalfEdge k).2) := by
  fin_cases k <;> rfl

/-- The rhombus slack on a radial edge is its density in the native measure. -/
theorem radialSlack_eq_halfEdgeWeight (H : UnitHexagon n) (f : Vertex n → ℝ) (k : Fin 6) :
    rhombusSlack (H.radial k) f =
      (LatticeDensities.fromLabels f).vertexHalfEdgeWeight H.center (radialHalfEdge k) := by
  have hj := H.j_lt_i
  have hn := H.i_add_two_le
  have hVertical : H.center.val.2.val < n := by
    change H.i + 1 < n
    omega
  have hHorizontal : H.center.val.1.val < H.center.val.2.val := by
    change H.j + 1 < H.i + 1
    omega
  have hDiagonal : 0 < H.center.val.1.val := by
    change 0 < H.j + 1
    omega
  rw [H.radial_slack]
  fin_cases k <;>
    simp only [radialHalfEdge, LatticeDensities.vertexHalfEdgeWeight, vertexHalfEdgeIndex,
      hVertical, hHorizontal, hDiagonal, dite_true]
  all_goals
    simp [density, verticalDensity, horizontalDensity, diagonalDensity, verticalSlack,
      horizontalSlack, diagonalSlack, valueAt, center, rim, Vertex.chart]
    repeat (split <;> try omega)
    ring

end QtSelection.LR.Hive.Fulton.UnitHexagon
