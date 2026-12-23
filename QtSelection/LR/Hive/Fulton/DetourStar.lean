import QtSelection.LR.Hive.Fulton.Detour
import QtSelection.LR.Hive.Fulton.Hexagon

/-!
# Forbidden turns near two adjacent flat rhombi

The six unit triangles of a lattice star link successive radial edges.
Across a flat radial edge, an incoming clockwise turn cannot have a
clockwise predecessor. If the following radial edge is flat as well,
the only counterclockwise predecessor is forbidden at its acute corner.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

namespace UnitHexagon

/-- The sector between radial edges `k` and `k + 1`. -/
def sector (H : UnitHexagon n) : Fin 6 → UnitTriangle n := by
  have hj := H.j_lt_i
  have hi := H.i_add_two_le
  exact ![.inr ⟨(⟨H.j + 1, by omega⟩, ⟨H.i + 1, by omega⟩), by change H.j + 1 < H.i + 1; omega⟩,
    .inl ⟨(⟨H.j + 1, by omega⟩, ⟨H.i + 1, by omega⟩), by change H.j + 1 ≤ H.i + 1; omega⟩,
    .inr ⟨(⟨H.j, by omega⟩, ⟨H.i + 1, by omega⟩), by change H.j < H.i + 1; omega⟩,
    .inl ⟨(⟨H.j, by omega⟩, ⟨H.i, by omega⟩), hj.le⟩,
    .inr ⟨(⟨H.j, by omega⟩, ⟨H.i, by omega⟩), hj⟩,
    .inl ⟨(⟨H.j + 1, by omega⟩, ⟨H.i, by omega⟩), Nat.succ_le_of_lt hj⟩]

/-- The actual grid edge along the `k`th radius. -/
def radialEdge (H : UnitHexagon n) (k : Fin 6) : GridEdge n := GridEdge.ofRhombus (H.radial k)

theorem incidentTriangles_radialEdge (H : UnitHexagon n) (k : Fin 6) :
    (H.radialEdge k).incidentTriangles = {H.sector (k - 1), H.sector k} := by
  change (GridEdge.ofRhombus (H.radial k)).incidentTriangles = _
  rw [incidentTriangles_of_dualRhombus (GridEdge.dualRhombus_ofRhombus (H.radial k))]
  fin_cases k <;> first | rfl | exact Finset.pair_comm _ _

theorem radialEdge_mem_sector (H : UnitHexagon n) (k : Fin 6) :
    H.radialEdge k ∈ triangleSides (H.sector k) := by
  rw [← mem_incidentTriangles_iff, H.incidentTriangles_radialEdge]
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem next_radialEdge_mem_sector (H : UnitHexagon n) (k : Fin 6) :
    H.radialEdge (k + 1) ∈ triangleSides (H.sector k) := by
  have hBack : ∀ k : Fin 6, k + 1 - 1 = k := by decide
  rw [← mem_incidentTriangles_iff, H.incidentTriangles_radialEdge, hBack]
  exact Finset.mem_insert_self _ _

theorem radialEdge_orientation_ccw (H : UnitHexagon n) (k : Fin 6) :
    (H.radialEdge k).orientation.ccw = (H.radialEdge (k + 1)).orientation := by
  fin_cases k <;> rfl

theorem radialEdge_orientation_cw (H : UnitHexagon n) (k : Fin 6) :
    (H.radialEdge k).orientation.cw = (H.radialEdge (k - 1)).orientation := by
  have h := congrArg EdgeOrientation.cw (H.radialEdge_orientation_ccw (k - 1))
  simpa only [sub_add_cancel, EdgeOrientation.cw_ccw] using h.symm

/-- A clockwise turn into the preceding sector via a flat radius cannot
follow a permitted turn if the next radius is flat as well. This is the
local restriction at the end of a walk in the flat-trapezoid argument. -/
theorem no_allowed_predecessor_at_flat_pair (H : UnitHexagon n) (k : Fin 6)
    {f : Vertex n → ℝ} (hk : rhombusSlack (H.radial k) f = 0)
    (hkNext : rhombusSlack (H.radial (k + 1)) f = 0)
    {p t : DirectedTurn n} (hFollow : p.Follows t)
    (hT : t.triangle = H.sector (k - 1)) (hEntry : t.entrySide = H.radialEdge k)
    (hCW : t.IsClockwise) (hp : p.Allowed f) (hPair : p.AllowedPair f t) : False := by
  have hP : p.triangle = H.sector k := by
    have hMem : p.triangle ∈ (H.radialEdge k).incidentTriangles := by
      rw [← hEntry, ← hFollow.1, mem_incidentTriangles_iff]
      exact triangleSide_mem_triangleSides _ _
    rw [H.incidentTriangles_radialEdge, Finset.mem_insert, Finset.mem_singleton] at hMem
    exact hMem.resolve_left fun he ↦ hFollow.2 (he.trans hT.symm)
  have hE : p.exit = (H.radialEdge k).orientation := by
    have hEq := congrArg GridEdge.orientation (hFollow.1.trans hEntry)
    simpa only [DirectedTurn.exitSide, triangleSide_orientation] using hEq
  rcases p.isClockwise_or_isCounterclockwise with hCW' | hCCW
  · apply hPair hCW' hCW
    rw [hFollow.1, hEntry]
    exact ⟨H.radial k, GridEdge.dualRhombus_ofRhombus _, hk⟩
  · have hOther : p.entry.cw = (H.radialEdge (k + 1)).orientation := by
      change p.exit = p.entry.ccw at hCCW
      rw [← H.radialEdge_orientation_ccw, ← hE, hCCW]
      cases p.entry <;> rfl
    apply hp hCCW
    rw [hP, hOther, triangleSide_eq_of_mem_triangleSides (H.next_radialEdge_mem_sector k)]
    exact ⟨H.radial (k + 1), GridEdge.dualRhombus_ofRhombus _, hkNext⟩

/-- A path beginning at a nonflat edge cannot leave the preceding sector
in the displayed direction. Either choice of entry for its last turn is
ruled out. This is the flat-trapezoid restriction on a path suffix. -/
theorem no_allowed_exit_at_flat_pair (H : UnitHexagon n) (k : Fin 6)
    {f : Vertex n → ℝ} (hk : rhombusSlack (H.radial k) f = 0)
    (hkNext : rhombusSlack (H.radial (k + 1)) f = 0)
    {t : DirectedTurn n} (hT : t.triangle = H.sector (k - 1))
    (hExit : t.exitSide = H.radialEdge (k - 1)) (hAllowed : t.Allowed f)
    (hPredecessor : ¬ DirectedTurn.FlatSide f t.entrySide ∨
      ∃ p : DirectedTurn n, p.Follows t ∧ p.Allowed f ∧ p.AllowedPair f t) : False := by
  have hNext : ∀ k : Fin 6, k - 1 + 1 = k := by decide
  have hE : t.exit = (H.radialEdge (k - 1)).orientation := by
    have hEq := congrArg GridEdge.orientation hExit
    simpa only [DirectedTurn.exitSide, triangleSide_orientation] using hEq
  have hEO : t.exit.ccw = (H.radialEdge k).orientation := by
    rw [hE, H.radialEdge_orientation_ccw, hNext]
  have hSide : triangleSide t.triangle (H.radialEdge k).orientation = H.radialEdge k := by
    rw [hT]
    have hMem := H.next_radialEdge_mem_sector (k - 1)
    rw [hNext] at hMem
    exact triangleSide_eq_of_mem_triangleSides hMem
  have hFlat : DirectedTurn.FlatSide f (H.radialEdge k) :=
    ⟨H.radial k, GridEdge.dualRhombus_ofRhombus _, hk⟩
  rcases t.isClockwise_or_isCounterclockwise with hCW | hCCW
  · have hEntry : t.entry = (H.radialEdge k).orientation := by
      change t.exit = t.entry.cw at hCW
      simpa only [hCW, EdgeOrientation.ccw_cw] using hEO
    have hSideEntry : t.entrySide = H.radialEdge k := by
      change triangleSide t.triangle t.entry = _
      rwa [hEntry]
    rcases hPredecessor with hNo | ⟨p, hp, hPermitted, hPair⟩
    · apply hNo
      rwa [hSideEntry]
    · exact H.no_allowed_predecessor_at_flat_pair k hk hkNext hp hT hSideEntry hCW hPermitted hPair
  · have hThird : t.entry.cw = (H.radialEdge k).orientation := by
      change t.exit = t.entry.ccw at hCCW
      rw [← hEO, hCCW]
      cases t.entry <;> rfl
    apply hAllowed hCCW
    rwa [hThird, hSide]

/-- The same exit restriction holds at the opposite sector, by the
hexagon equality for the two pairs of radial slacks. -/
theorem no_allowed_exit_at_opposite_flat_pair (H : UnitHexagon n) (k : Fin 6)
    {f : Vertex n → ℝ} (hf : RhombusConcave f) (hk : rhombusSlack (H.radial k) f = 0)
    (hkNext : rhombusSlack (H.radial (k + 1)) f = 0)
    {t : DirectedTurn n} (hT : t.triangle = H.sector (k + 3 - 1))
    (hExit : t.exitSide = H.radialEdge (k + 3 - 1)) (hAllowed : t.Allowed f)
    (hPredecessor : ¬ DirectedTurn.FlatSide f t.entrySide ∨
      ∃ p : DirectedTurn n, p.Follows t ∧ p.Allowed f ∧ p.AllowedPair f t) : False := by
  have hNext : ∀ k : Fin 6, k + 3 + 1 = k + 4 := by decide
  obtain ⟨hA, hB⟩ := H.opposite_flat_of_flat_pair hf k hk hkNext
  have hB' : rhombusSlack (H.radial ((k + 3) + 1)) f = 0 := by rwa [hNext]
  exact H.no_allowed_exit_at_flat_pair (k + 3) hA hB' hT hExit hAllowed hPredecessor

end UnitHexagon

end QtSelection.LR.Hive.Fulton
