import QtSelection.LR.Hive.Fulton.Detour

/-! # Triangle neighbors across the common side of two turns -/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

namespace DirectedTurn

/-- Neighboring turns read the same orientation at their common side. -/
theorem Follows.exit_eq_entry {p q : DirectedTurn n} (h : p.Follows q) :
    p.exit = q.entry := by
  simpa only [entrySide, exitSide, triangleSide_orientation] using congrArg GridEdge.orientation h.1

/-- A side containing two distinct triangles is a rhombus edge. The
triangles are the two halves of that rhombus. -/
theorem rhombus_of_two_incident {e : GridEdge n} {p q : UnitTriangle n}
    (hp : p ∈ e.incidentTriangles) (hq : q ∈ e.incidentTriangles) (hne : p ≠ q) :
    ∃ r, e.dualRhombus = some r ∧
      ((p = (rhombusTriangles r).1 ∧ q = (rhombusTriangles r).2) ∨
       (p = (rhombusTriangles r).2 ∧ q = (rhombusTriangles r).1)) := by
  cases he : e.dualRhombus with
  | none =>
    simp [GridEdge.incidentTriangles, he] at hp hq
    exact (hne (hp.trans hq.symm)).elim
  | some r =>
    refine ⟨r, rfl, ?_⟩
    rw [incidentTriangles_of_dualRhombus he, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with hp | hp
    · exact Or.inl ⟨hp, hq.resolve_left fun heq ↦ hne (hp.trans heq.symm)⟩
    · exact Or.inr ⟨hp, hq.resolve_right fun heq ↦ hne (hp.trans heq.symm)⟩

/-- The triangle on the other side of an interior edge is unique. -/
theorem other_triangle_unique {e : GridEdge n} {p q s : UnitTriangle n}
    (hp : p ∈ e.incidentTriangles) (hq : q ∈ e.incidentTriangles)
    (hs : s ∈ e.incidentTriangles) (hpq : p ≠ q) (hps : p ≠ s) : q = s := by
  obtain ⟨r, hr, hSides⟩ := rhombus_of_two_incident hp hq hpq
  rw [incidentTriangles_of_dualRhombus hr, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hSides with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact hq.trans (hs.resolve_left fun he ↦ hps (hp.trans he.symm)).symm
  · exact hq.trans (hs.resolve_right fun he ↦ hps (hp.trans he.symm)).symm

theorem entry_incident (p : DirectedTurn n) : p.triangle ∈ p.entrySide.incidentTriangles :=
  (mem_incidentTriangles_iff _ _).mpr (triangleSide_mem_triangleSides _ _)

theorem exit_incident (p : DirectedTurn n) : p.triangle ∈ p.exitSide.incidentTriangles :=
  (mem_incidentTriangles_iff _ _).mpr (triangleSide_mem_triangleSides _ _)

/-- A flat side always has a neighboring triangle in the diagram. -/
theorem exists_follower_of_flat {h : Vertex n → ℝ} {p : DirectedTurn n}
    (he : FlatSide h p.exitSide) : ∃ q : DirectedTurn n, p.Follows q := by
  obtain ⟨r, hr, _⟩ := he
  have hm := p.exit_incident
  rw [incidentTriangles_of_dualRhombus hr, Finset.mem_insert, Finset.mem_singleton] at hm
  have hEdge := GridEdge.ofRhombus_of_dualRhombus hr
  obtain ⟨a, ha⟩ := rhombusTriangles_has_up r
  obtain ⟨b, hb⟩ := rhombusTriangles_has_down r
  have hDistinct : (rhombusTriangles r).1 ≠ (rhombusTriangles r).2 := by
    rw [ha, hb]
    exact Sum.inl_ne_inr
  have make (t : UnitTriangle n) (hn : p.triangle ≠ t) (ht : p.exitSide ∈ triangleSides t) :
      ∃ q : DirectedTurn n, p.Follows q := by
    let e := p.exitSide.orientation
    let q : DirectedTurn n := ⟨t, e, e.cw, (EdgeOrientation.cw_ne_self _).symm⟩
    exact ⟨q, (triangleSide_eq_of_mem_triangleSides ht).symm, hn⟩
  rcases hm with hp | hp
  · exact make _ (hp ▸ hDistinct) (hEdge ▸ (shortEdge_mem_triangleSides r).2)
  · exact make _ (hp ▸ hDistinct.symm) (hEdge ▸ (shortEdge_mem_triangleSides r).1)

/-- Replacing only the exit by its clockwise choice retains the entering
side and triangle. -/
def clockwiseChoice (t : DirectedTurn n) : DirectedTurn n :=
  ⟨t.triangle, t.entry, t.entry.cw, (EdgeOrientation.cw_ne_self _).symm⟩

theorem clockwiseChoice_isClockwise (t : DirectedTurn n) : t.clockwiseChoice.IsClockwise := rfl

end DirectedTurn

end QtSelection.LR.Hive.Fulton
