import QtSelection.LR.Hive.Fulton.CornerTurns

/-!
# The local geometry of an evil turn

Read a supported turn in reverse. Its two directed edges give counterclockwise
turns through the triangles on the same side of the path. The intervening
clockwise turns follow the vertex fan. The required positive densities are
exactly those of the shared radii between successive clockwise turns.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

namespace UnitHexagon

/-- The five local turns of Bercovici, Collins, Dykema, Li, and Timotin, Proposition 2.2.
Indices run clockwise around the vertex, starting with the radius to the previous vertex. -/
inductive EvilTurn (H : UnitHexagon n) (f : Vertex n → ℝ) (p : Fin 6) : Fin 6 → Prop
  | backtrack : 0 < rhombusSlack (H.radial (p + 2)) f →
      0 < rhombusSlack (H.radial (p + 3)) f → 0 < rhombusSlack (H.radial (p + 4)) f →
      EvilTurn H f p p
  | clockwise120 : EvilTurn H f p (p + 2)
  | straight : EvilTurn H f p (p + 3)
  | counterclockwise120 : 0 < rhombusSlack (H.radial (p + 2)) f → EvilTurn H f p (p + 4)
  | counterclockwise60 : 0 < rhombusSlack (H.radial (p + 2)) f →
      0 < rhombusSlack (H.radial (p + 3)) f → EvilTurn H f p (p + 5)

private theorem side_prev_radial (H : UnitHexagon n) (k : Fin 6) :
    triangleSide (H.sector (k - 1)) (H.radialEdge k).orientation = H.radialEdge k := by
  have hm := H.next_radialEdge_mem_sector (k - 1)
  rw [sub_add_cancel _ (1 : Fin 6)] at hm
  exact triangleSide_eq_of_mem_triangleSides hm

private theorem side_radial (H : UnitHexagon n) (k : Fin 6) :
    triangleSide (H.sector k) (H.radialEdge k).orientation = H.radialEdge k :=
  triangleSide_eq_of_mem_triangleSides (H.radialEdge_mem_sector k)

/-- The counterclockwise marker for travel towards the center along radius `k`. -/
def inwardAcute (H : UnitHexagon n) (k : Fin 6) : DirectedTurn n :=
  let d := (H.radialEdge (k - 1)).orientation
  ⟨H.sector (k - 1), d.cw, d, EdgeOrientation.cw_ne_self d⟩

/-- The counterclockwise marker for travel away from the center along radius `k`. -/
def outwardAcute (H : UnitHexagon n) (k : Fin 6) : DirectedTurn n :=
  let d := (H.radialEdge (k + 1)).orientation
  ⟨H.sector k, d, d.ccw, (EdgeOrientation.ccw_ne_self d).symm⟩

/-- One clockwise turn from radius `k` to radius `k - 1`. -/
def clockwiseRadial (H : UnitHexagon n) (k : Fin 6) : DirectedTurn n :=
  let d := (H.radialEdge k).orientation
  ⟨H.sector (k - 1), d, d.cw, (EdgeOrientation.cw_ne_self d).symm⟩

@[simp] theorem inwardAcute_isCounterclockwise (H : UnitHexagon n) (k : Fin 6) :
    (H.inwardAcute k).IsCounterclockwise := by
  exact (EdgeOrientation.ccw_cw _).symm

@[simp] theorem outwardAcute_isCounterclockwise (H : UnitHexagon n) (k : Fin 6) :
    (H.outwardAcute k).IsCounterclockwise := rfl

@[simp] theorem clockwiseRadial_isClockwise (H : UnitHexagon n) (k : Fin 6) :
    (H.clockwiseRadial k).IsClockwise := rfl

@[simp] theorem inwardAcute_exitSide (H : UnitHexagon n) (k : Fin 6) :
    (H.inwardAcute k).exitSide = H.radialEdge (k - 1) := H.side_radial (k - 1)

@[simp] theorem outwardAcute_entrySide (H : UnitHexagon n) (k : Fin 6) :
    (H.outwardAcute k).entrySide = H.radialEdge (k + 1) :=
  triangleSide_eq_of_mem_triangleSides (H.next_radialEdge_mem_sector k)

@[simp] theorem clockwiseRadial_entrySide (H : UnitHexagon n) (k : Fin 6) :
    (H.clockwiseRadial k).entrySide = H.radialEdge k := H.side_prev_radial _

@[simp] theorem clockwiseRadial_exitSide (H : UnitHexagon n) (k : Fin 6) :
    (H.clockwiseRadial k).exitSide = H.radialEdge (k - 1) := by
  change triangleSide (H.sector (k - 1)) (H.radialEdge k).orientation.cw = _
  rw [H.radialEdge_orientation_cw]
  exact H.side_radial _

end UnitHexagon

end QtSelection.LR.Hive.Fulton
