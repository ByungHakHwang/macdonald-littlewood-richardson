import QtSelection.LR.Hive.Fulton.DetourContinuation
import QtSelection.LR.Hive.Fulton.InwardDirection

/-!
# Initialization for the flat-rhombus detour argument

The first turn enters from a nonflat edge at a minimum of the variation
potential. The potential inequalities at that vertex exclude the only
two-flat obstruction that would require a longer preceding trace.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

namespace UnitHexagon

/-- Entering a sector along its later radial edge reads the outward
potential difference. -/
theorem incoming_at_next_radius (H : UnitHexagon n) (f : Vertex n → ℝ) (k : Fin 6) :
    triangleIncoming (fun e : GridEdge n ↦ e.signedLabel f) (H.sector (k - 1))
      (H.radialEdge k).orientation = f (H.rim k) - f H.center := by
  fin_cases k <;> first | rfl | exact neg_sub _ _

/-- Entering a sector along its earlier radial edge reads the inward
potential difference. -/
theorem incoming_at_radius (H : UnitHexagon n) (f : Vertex n → ℝ) (k : Fin 6) :
    triangleIncoming (fun e : GridEdge n ↦ e.signedLabel f) (H.sector k)
      (H.radialEdge k).orientation = f H.center - f (H.rim k) := by
  fin_cases k <;> first | rfl | exact neg_sub _ _

/-- The initial turn is supported, enters from a nonflat side, and is
admissible. A clockwise initial turn cannot lead into two flat sides. -/
theorem exists_initial_turn_with_priority (H : UnitHexagon n) (k : Fin 6) {h f : Vertex n → ℝ}
    (hfMin : ∀ y, f H.center ≤ f y) (hRise : f H.center < f (H.rim k))
    (hPos : 0 < rhombusSlack (H.radial k) h)
    (hFeasible : ∀ r, rhombusSlack r h = 0 → 0 ≤ rhombusSlack r f) :
    ∃ p : DirectedTurn n, p.Allowed h ∧
      p.Supported (fun e : GridEdge n ↦ e.signedLabel f) ∧
      ¬ DirectedTurn.FlatSide h p.entrySide ∧
      (p.IsClockwise → ∀ q : DirectedTurn n, p.Follows q → DirectedTurn.FlatSide h p.exitSide →
        ¬ DirectedTurn.FlatSide h (triangleSide q.triangle q.entry.cw)) ∧
      (p.IsCounterclockwise → 0 ≤ triangleIncoming (fun e : GridEdge n ↦ e.signedLabel f)
        p.triangle p.entry.cw) := by
  let φ := fun e : GridEdge n ↦ e.signedLabel f
  let t := H.sector (k - 1)
  let d := (H.radialEdge k).orientation
  have hIn : 0 < triangleIncoming φ t d := by
    rw [show triangleIncoming φ t d = _ from H.incoming_at_next_radius f k]
    exact sub_pos.mpr hRise
  have hEnter : triangleSide t d = H.radialEdge k := by
    have hMem := H.next_radialEdge_mem_sector (k - 1)
    rw [sub_add_cancel _ (1 : Fin 6)] at hMem
    exact triangleSide_eq_of_mem_triangleSides hMem
  have hNonflat : ¬ DirectedTurn.FlatSide h (triangleSide t d) := by
    rw [hEnter, H.flatSide_radialEdge]
    exact hPos.ne'
  have hShort : triangleSide t d.cw = H.radialEdge (k - 1) := by
    change triangleSide t (H.radialEdge k).orientation.cw = _
    rw [H.radialEdge_orientation_cw]
    exact triangleSide_eq_of_mem_triangleSides (H.radialEdge_mem_sector (k - 1))
  have hThrough : triangleIncoming φ t d.cw = f H.center - f (H.rim (k - 1)) := by
    change triangleIncoming φ t (H.radialEdge k).orientation.cw = _
    rw [H.radialEdge_orientation_cw]
    exact H.incoming_at_radius f (k - 1)
  by_cases hCW : triangleIncoming φ t d.cw < 0
  · let p : DirectedTurn n := ⟨t, d, d.cw, (EdgeOrientation.cw_ne_self _).symm⟩
    have hNotCCW : ¬ p.IsCounterclockwise := by
      intro he
      change d.cw = d.ccw at he
      exact (show ∀ a : EdgeOrientation, a.cw ≠ a.ccw by decide) _ he
    refine ⟨p, fun he ↦ (hNotCCW he).elim, ⟨hIn, hCW⟩, hNonflat, ?_,
      fun he ↦ (hNotCCW he).elim⟩
    intro _ q hp hFlat hFlatNext
    have hPE : p.exitSide = H.radialEdge (k - 1) := hShort
    have hQE := hp.1.symm.trans hPE
    have hQT : q.triangle = H.sector (k - 1 - 1) := by
      have hMem : q.triangle ∈ (H.radialEdge (k - 1)).incidentTriangles := by
        rw [← hQE, mem_incidentTriangles_iff]
        exact triangleSide_mem_triangleSides _ _
      rw [H.incidentTriangles_radialEdge, Finset.mem_insert, Finset.mem_singleton] at hMem
      exact hMem.resolve_right (fun he ↦ hp.2 he.symm)
    have hQD : q.entry = (H.radialEdge (k - 1)).orientation := by
      simpa only [DirectedTurn.entrySide, triangleSide_orientation] using congrArg GridEdge.orientation hQE
    have hNext : triangleSide q.triangle q.entry.cw = H.radialEdge (k - 1 - 1) := by
      rw [hQT, hQD, H.radialEdge_orientation_cw]
      exact triangleSide_eq_of_mem_triangleSides (H.radialEdge_mem_sector (k - 1 - 1))
    rw [hPE, H.flatSide_radialEdge] at hFlat
    rw [hNext, H.flatSide_radialEdge] at hFlatNext
    have hA := hFeasible _ hFlat
    have hB := hFeasible _ hFlatNext
    rw [H.radial_slack, sub_add_cancel _ (1 : Fin 6)] at hA
    rw [H.radial_slack, sub_add_cancel _ (1 : Fin 6)] at hB
    linarith only [hA, hB, hfMin (H.rim (k - 1 - 1 - 1)), hRise]
  · have hStrict : f (H.rim (k - 1)) = f H.center := by
      rw [hThrough, not_lt] at hCW
      exact le_antisymm (sub_nonneg.mp hCW) (hfMin _)
    have hShortNonflat : ¬ DirectedTurn.FlatSide h (triangleSide t d.cw) := by
      rw [hShort, H.flatSide_radialEdge]
      intro hFlat
      have hh := hFeasible _ hFlat
      rw [H.radial_slack, sub_add_cancel _ (1 : Fin 6), hStrict] at hh
      linarith only [hh, hfMin (H.rim (k - 1 - 1)), hRise]
    obtain ⟨e, he, hOut⟩ := exists_exiting_triangleSide_of_pos_incoming φ t
      (sum_signedLabel_triangleSide f t) d hIn
    have hCCW : e = d.ccw := (EdgeOrientation.cases_ne he).resolve_left (fun hc ↦ hCW (hc ▸ hOut))
    let p : DirectedTurn n := ⟨t, d, d.ccw, (EdgeOrientation.ccw_ne_self _).symm⟩
    have hChosen : triangleIncoming φ t d.ccw < 0 := by simpa only [hCCW] using hOut
    refine ⟨p, fun _ ↦ hShortNonflat, ⟨hIn, hChosen⟩, hNonflat, ?_, fun _ ↦ ?_⟩
    swap
    · change 0 ≤ triangleIncoming φ t d.cw
      rw [hThrough, hStrict, sub_self]
    intro he
    change d.ccw = d.cw at he
    exact ((show ∀ a : EdgeOrientation, a.ccw ≠ a.cw by decide) _ he).elim

end UnitHexagon

/-- A nonzero feasible inward direction gives a supported starting turn
whose first continuation has no exceptional two-flat obstruction. -/
theorem exists_initialized_turn_with_priority {h f : Vertex n → ℝ} (hh : RhombusConcave h)
    (hBorder : ∀ p, ¬ IsInterior p → f p = 0) (hNegative : ∃ p, f p < 0)
    (hFeasible : ∀ r, rhombusSlack r h = 0 → 0 ≤ rhombusSlack r f) :
    ∃ p : DirectedTurn n, p.Allowed h ∧
      p.Supported (fun e : GridEdge n ↦ e.signedLabel f) ∧
      ¬ DirectedTurn.FlatSide h p.entrySide ∧
      (p.IsClockwise → ∀ q : DirectedTurn n, p.Follows q → DirectedTurn.FlatSide h p.exitSide →
        ¬ DirectedTurn.FlatSide h (triangleSide q.triangle q.entry.cw)) ∧
      (p.IsCounterclockwise → 0 ≤ triangleIncoming (fun e : GridEdge n ↦ e.signedLabel f)
        p.triangle p.entry.cw) := by
  obtain ⟨H, k, hMin, hPos, hRise⟩ :=
    exists_minimum_hexagon_with_positive_nonflat_radius hh hBorder hNegative hFeasible
  exact H.exists_initial_turn_with_priority k hMin hRise hPos hFeasible

end QtSelection.LR.Hive.Fulton
