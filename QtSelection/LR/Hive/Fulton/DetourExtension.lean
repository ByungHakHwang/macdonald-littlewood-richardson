import QtSelection.LR.Hive.Fulton.CornerTurns
import QtSelection.LR.Hive.Fulton.DetourTrace
import QtSelection.LR.Hive.Fulton.TurnNeighbors

/-!
# Preferred continuation through the native triangular domain

A putative obstruction supplies four triangles with a common corner.
The corner must then be interior, where the hexagon slack identities
exclude the obstruction. This permits the walk to extend also when
one of its edges is near the boundary of the domain.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation SimpleGraph

variable {n : ℕ}

namespace PreferredTrace

variable {h f : Vertex n → ℝ} {first last : DirectedTurn n}
variable {w : (turnGraph n).Walk (.inl first.entrySide) (.inl last.exitSide)}

private abbrev variation (f : Vertex n → ℝ) (e : GridEdge n) : ℝ := e.signedLabel f

/-- The terminal clockwise turn cannot be followed by a trial clockwise
turn across two flat sides. The initial case follows from the choice of
a minimum of the inward variation. -/
theorem terminal_guard (ht : PreferredTrace h (variation f) first last w)
    (hh : RhombusConcave h) {t : DirectedTurn n} (hFollow : last.Follows t)
    (hFlat : DirectedTurn.FlatSide h last.exitSide) :
    last.IsClockwise → ¬ DirectedTurn.FlatSide h (triangleSide t.triangle t.entry.cw) := by
  intro hCW hThird
  rcases ht.predecessor_with_prefix_or_initial with hInit | ⟨p, hp, hpAllow, _, hpPre⟩
  · exact hInit.guard hCW t hFollow hFlat hThird
  · let q := t.clockwiseChoice
    have hLQ : last.Follows q := hFollow
    have hQFlat : DirectedTurn.FlatSide h q.exitSide := hThird
    obtain ⟨b, hb⟩ := DirectedTurn.exists_follower_of_flat hQFlat
    obtain ⟨H, k, _, hEntry, hExit, hSector⟩ :=
      UnitHexagon.exists_radial_sector_of_clockwise_flanked hp hLQ hb hCW t.clockwiseChoice_isClockwise
    have hCommon := hLQ.1.trans hEntry
    rw [hCommon, H.flatSide_radialEdge] at hFlat
    rw [hExit, H.flatSide_radialEdge] at hQFlat
    exact H.not_clockwise_predecessor_at_two_flat_sides k hh hQFlat hFlat
      hSector hCommon hp hpAllow hpPre hCW

/-- If the last acute turn of a proposed swerve were forbidden, the
neighbor beyond its flat third edge would force the obstructing hexagon
to lie in the interior. -/
theorem swerve_exit_guard (ht : PreferredTrace h (variation f) first last w)
    (hh : RhombusConcave h) {q s : DirectedTurn n} (hFollow : last.Follows q)
    (hQ : q.IsClockwise) (hQS : q.Follows s) (hFlat : DirectedTurn.FlatSide h q.exitSide) :
    ¬ DirectedTurn.FlatSide h (triangleSide s.triangle s.entry.cw) := by
  intro hThird
  let t := s.clockwiseChoice
  have hQT : q.Follows t := hQS
  have hTFlat : DirectedTurn.FlatSide h t.exitSide := hThird
  obtain ⟨b, hb⟩ := DirectedTurn.exists_follower_of_flat hTFlat
  obtain ⟨H, k, _, hEntry, hExit, hSector⟩ :=
    UnitHexagon.exists_radial_sector_of_clockwise_flanked hFollow hQT hb hQ s.clockwiseChoice_isClockwise
  have hCommon := hQT.1.trans hEntry
  rw [hCommon, H.flatSide_radialEdge] at hFlat
  have hQExit : q.exit = (H.radialEdge k).orientation := by
    simpa only [DirectedTurn.exitSide, triangleSide_orientation] using congrArg GridEdge.orientation hCommon
  have hQEntry : q.entry = (H.radialEdge (k + 1)).orientation := by
    change q.exit = q.entry.cw at hQ
    rw [← H.radialEdge_orientation_ccw, ← hQExit, hQ, EdgeOrientation.ccw_cw]
  have hQSide : q.entrySide = H.radialEdge (k + 1) := by
    change triangleSide q.triangle q.entry = _
    rw [hSector, hQEntry]
    exact triangleSide_eq_of_mem_triangleSides (H.next_radialEdge_mem_sector k)
  have hLastExit := hFollow.1.trans hQSide
  have hLast : last.triangle = H.sector (k + 1) := by
    have hMem : last.triangle ∈ (H.radialEdge (k + 1)).incidentTriangles := by
      rw [← hLastExit]
      exact last.exit_incident
    rw [H.incidentTriangles_radialEdge, add_sub_cancel_right _ (1 : Fin 6), Finset.mem_insert, Finset.mem_singleton] at hMem
    exact hMem.resolve_left fun he ↦ hFollow.2 (he.trans hSector.symm)
  apply H.not_flat_third_at_detour_exit (k + 1) hh (by rwa [add_sub_cancel_right _ (1 : Fin 6)])
    hLast hLastExit ht.allowed ht.hasPredecessorOrNonflatStart
  rwa [add_sub_cancel_right _ (1 : Fin 6), ← hExit]

/-- A valid preferred trace ending at a supported side can continue
through a single turn or through a swerve. -/
theorem exists_continuation (ht : PreferredTrace h (variation f) first last w)
    (hh : RhombusConcave h) (hBorder : ∀ p, ¬ IsInterior p → f p = 0)
    (hFeasible : ∀ r, rhombusSlack r h = 0 → 0 ≤ rhombusSlack r f) :
    PreferredContinuation h (variation f) last := by
  obtain ⟨u, d, hn, he, hIn, hNe, _⟩ :=
    exists_next_supported_turn (variation f) (fun _ hr ↦ signedLabel_boundary_eq_zero_of_zeroBorder hBorder hr)
      (sum_signedLabel_triangleSide f) last.triangle last.exit ht.exit_lt_zero
  let t : DirectedTurn n := ⟨u, last.exit, d, hNe.symm⟩
  have hFollow : last.Follows t := ⟨he.symm, hn.symm⟩
  apply AllowedContinuation.preferred
  apply exists_allowed_continuation_of_guards hFeasible hFollow hIn ht.enter_pos_of_clockwise
  · intro hFlat hThird hCW
    exact ht.terminal_guard hh hFollow hFlat hCW hThird
  · intro q s hQ hQEntry hQCW _ hQS _ hFlat
    have hh' : last.Follows q := by
      simpa only [DirectedTurn.Follows, DirectedTurn.entrySide, hQ, hQEntry] using hFollow
    exact ht.swerve_exit_guard hh hh' hQCW hQS hFlat

end PreferredTrace

/-- Nonzero inward variation yields a preferred trace that reaches a
first repeated vertex of the native graph. -/
theorem exists_first_repeat_of_negative_direction {h f : Vertex n → ℝ}
    (hh : RhombusConcave h) (hBorder : ∀ p, ¬ IsInterior p → f p = 0)
    (hNegative : ∃ p, f p < 0)
    (hFeasible : ∀ r, rhombusSlack r h = 0 → 0 ≤ rhombusSlack r f) :
    ∃ first : DirectedTurn n,
      PreferredTrace.FirstRepeat h (fun e : GridEdge n ↦ e.signedLabel f) first := by
  obtain ⟨first, hFirst⟩ := DirectedTurn.exists_initialized hh hBorder hNegative hFeasible
  exact ⟨first, PreferredTrace.exists_first_repeat hFirst
    (fun ht _ ↦ ht.exists_continuation hh hBorder hFeasible)⟩

end QtSelection.LR.Hive.Fulton
