import QtSelection.LR.Hive.Fulton.BoundaryFan
import QtSelection.LR.Hive.Fulton.BadRhombus

/-!
# Lattice corners of turns

Two consecutive clockwise turns wind around the same lattice vertex.
Across a shared side this follows from the neighboring triangle charts.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

/-- Either endpoint of a triangle side is a vertex of that triangle. -/
theorem mem_triangleVertices_of_mem_triangleSide_vertices {t : UnitTriangle n}
    {d : EdgeOrientation} {p : Vertex n} (hp : p ∈ (triangleSide t d).vertices) :
    p ∈ triangleVertices t := by
  rcases t with ⟨⟨j, i⟩, hji⟩ | t
  · cases d <;>
      simp only [triangleSide, GridEdge.vertices, Finset.mem_insert, Finset.mem_singleton] at hp <;>
      simp only [triangleVertices, Finset.mem_insert, Finset.mem_singleton]
    · exact hp.imp id Or.inl
    · exact Or.inr hp
    · exact hp.imp id Or.inr
  · obtain ⟨r, hr, ht⟩ := (mem_triangleSides_down_iff _ t).mp (triangleSide_mem_triangleSides _ _)
    rw [← GridEdge.ofRhombus_of_dualRhombus hr, vertices_ofRhombus, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rw [← ht]
    exact ((mem_both_rhombus_triangleVertices_iff r p).mpr hp).2

private theorem clockwise_rhombus_corners (r : RhombusIndex n) :
    let e := GridEdge.ofRhombus r
    let d := e.orientation
    (∃ x, x ∈ e.vertices ∧
      x ∈ (triangleSide (rhombusTriangles r).1 d.ccw).vertices ∧
      x ∈ (triangleSide (rhombusTriangles r).2 d.cw).vertices) ∧
    (∃ x, x ∈ e.vertices ∧
      x ∈ (triangleSide (rhombusTriangles r).2 d.ccw).vertices ∧
      x ∈ (triangleSide (rhombusTriangles r).1 d.cw).vertices) := by
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hi⟩))
  · let r : RhombusIndex n := .inl ⟨(j, i), hji⟩
    have hi : 0 < i.val := Nat.zero_lt_of_lt hji
    refine ⟨⟨(rhombusSharedVertices r).1, ?_, ?_, ?_⟩,
      ⟨(rhombusSharedVertices r).2, ?_, ?_, ?_⟩⟩
    all_goals
      try first | exact Finset.mem_insert_self _ _ |
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hRow : i.val - 1 + 1 = i.val := by omega
    apply Finset.mem_insert.mpr
    exact Or.inl (Saturation.chart_row_congr (hi := Nat.le_of_lt i.isLt) hRow.symm)
  · let r : RhombusIndex n := .inr (.inl ⟨(j, i), hji⟩)
    have hi : 0 < i.val := Nat.zero_lt_of_lt hji
    refine ⟨⟨(rhombusSharedVertices r).2, ?_, ?_, ?_⟩,
      ⟨(rhombusSharedVertices r).1, ?_, ?_, ?_⟩⟩
    all_goals
      try first | exact Finset.mem_insert_self _ _ |
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hRow : i.val - 1 + 1 = i.val := by omega
    apply Finset.mem_insert_of_mem
    apply Finset.mem_singleton.mpr
    exact Saturation.chart_row_congr (hi := Nat.le_of_lt i.isLt) hRow.symm
  · let r : RhombusIndex n := .inr (.inr ⟨⟨(j, i), hji⟩, hi⟩)
    refine ⟨⟨(rhombusSharedVertices r).2, ?_, ?_, ?_⟩,
      ⟨(rhombusSharedVertices r).1, ?_, ?_, ?_⟩⟩ <;>
      first | exact Finset.mem_insert_self _ _ |
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

namespace DirectedTurn

/-- The entry and exit sides of a turn meet at this lattice vertex. -/
def HasCorner (t : DirectedTurn n) (x : Vertex n) : Prop :=
  x ∈ t.entrySide.vertices ∧ x ∈ t.exitSide.vertices

theorem HasCorner.mem_triangleVertices {t : DirectedTurn n} {x : Vertex n} (h : t.HasCorner x) :
    x ∈ triangleVertices t.triangle :=
  mem_triangleVertices_of_mem_triangleSide_vertices h.1

private theorem Follows.exists_rhombus {p t : DirectedTurn n} (h : p.Follows t) :
    ∃ r, GridEdge.ofRhombus r = p.exitSide ∧
      (p.triangle = (rhombusTriangles r).1 ∧ t.triangle = (rhombusTriangles r).2 ∨
        p.triangle = (rhombusTriangles r).2 ∧ t.triangle = (rhombusTriangles r).1) := by
  have hp : p.triangle ∈ p.exitSide.incidentTriangles :=
    (mem_incidentTriangles_iff _ _).mpr (triangleSide_mem_triangleSides _ _)
  have ht : t.triangle ∈ p.exitSide.incidentTriangles := by
    rw [h.1]
    exact (mem_incidentTriangles_iff _ _).mpr (triangleSide_mem_triangleSides _ _)
  cases hr : p.exitSide.dualRhombus with
  | none =>
      simp [GridEdge.incidentTriangles, hr] at hp ht
      exact (h.2 (hp.trans ht.symm)).elim
  | some r =>
      refine ⟨r, GridEdge.ofRhombus_of_dualRhombus hr, ?_⟩
      rw [incidentTriangles_of_dualRhombus hr] at hp ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp ht
      rcases hp with hp | hp <;> rcases ht with ht | ht
      · exact (h.2 (hp.trans ht.symm)).elim
      · exact Or.inl ⟨hp, ht⟩
      · exact Or.inr ⟨hp, ht⟩
      · exact (h.2 (hp.trans ht.symm)).elim

/-- Two consecutive clockwise turns share a corner. -/
theorem exists_common_corner_of_clockwise_follow {p t : DirectedTurn n} (h : p.Follows t)
    (hp : p.IsClockwise) (ht : t.IsClockwise) :
    ∃ x, p.HasCorner x ∧ t.HasCorner x := by
  obtain ⟨r, hr, hOrder⟩ := h.exists_rhombus
  let e := GridEdge.ofRhombus r
  let d := e.orientation
  have hExit : p.exit = d := by
    simpa only [d, e, exitSide, triangleSide_orientation] using (congrArg GridEdge.orientation hr).symm
  have hEntry : t.entry = d := by
    simpa only [d, e, entrySide, triangleSide_orientation] using (congrArg GridEdge.orientation (hr.trans h.1)).symm
  have hPrev : p.entry = d.ccw := by
    rw [← hExit, show p.exit = p.entry.cw from hp, EdgeOrientation.ccw_cw]
  have hNext : t.exit = d.cw := by rw [show t.exit = t.entry.cw from ht, hEntry]
  have hCorners := clockwise_rhombus_corners r
  rcases hOrder with ⟨hP, hT⟩ | ⟨hP, hT⟩
  · obtain ⟨x, hx, hP', hT'⟩ := hCorners.1
    refine ⟨x, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa only [entrySide, hPrev, hP] using hP'
    · simpa only [← hr] using hx
    · simpa only [← h.1, ← hr] using hx
    · simpa only [exitSide, hNext, hT] using hT'
  · obtain ⟨x, hx, hP', hT'⟩ := hCorners.2
    refine ⟨x, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa only [entrySide, hPrev, hP] using hP'
    · simpa only [← hr] using hx
    · simpa only [← h.1, ← hr] using hx
    · simpa only [exitSide, hNext, hT] using hT'


/-- Two successive crossings cannot return to the original triangle. -/
theorem Follows.triangle_ne_two_steps {a p q : DirectedTurn n} (ha : a.Follows p) (hp : p.Follows q) :
    a.triangle ≠ q.triangle := by
  intro he
  obtain ⟨r, hr, hOrder⟩ := ha.exists_rhombus
  have hA : p.exitSide ∈ triangleSides a.triangle := by
    rw [he, hp.1]
    exact triangleSide_mem_triangleSides _ _
  have hP : p.exitSide ∈ triangleSides p.triangle := triangleSide_mem_triangleSides _ _
  have hSide : p.exitSide = GridEdge.ofRhombus r := by
    rcases hOrder with ⟨hAu, hPd⟩ | ⟨hAd, hPu⟩
    · rw [hAu] at hA
      rw [hPd] at hP
      exact sharedEdge_eq_ofRhombus _ _ hA hP
    · rw [hAd] at hA
      rw [hPu] at hP
      exact sharedEdge_eq_ofRhombus _ _ hP hA
  exact p.entrySide_ne_exitSide ((hr.trans ha.1).symm.trans hSide.symm)

private theorem Follows.triangle_color_ne {p q : DirectedTurn n} (hp : p.Follows q) :
    p.triangle.isLeft ≠ q.triangle.isLeft := by
  obtain ⟨r, _, hOrder⟩ := hp.exists_rhombus
  obtain ⟨t, ht⟩ := rhombusTriangles_has_up r
  obtain ⟨u, hu⟩ := rhombusTriangles_has_down r
  rcases hOrder with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ <;>
    simp only [hP, hQ, ht, hu, Sum.isLeft] <;> decide

/-- Four consecutive turns visit four distinct triangles. -/
theorem Follows.four_triangles_injective {a p q b : DirectedTurn n}
    (ha : a.Follows p) (hp : p.Follows q) (hq : q.Follows b) :
    Function.Injective (![a.triangle, p.triangle, q.triangle, b.triangle] : Fin 4 → UnitTriangle n) := by
  have hAP := ha.2
  have hPQ := hp.2
  have hQB := hq.2
  have hAQ := ha.triangle_ne_two_steps hp
  have hPB := hp.triangle_ne_two_steps hq
  have hAB : a.triangle ≠ b.triangle := by
    intro he
    have hA := ha.triangle_color_ne
    have hP := hp.triangle_color_ne
    have hQ := hq.triangle_color_ne
    rw [he] at hA
    generalize p.triangle.isLeft = A at hA hP
    generalize q.triangle.isLeft = B at hP hQ
    generalize b.triangle.isLeft = C at hA hQ
    cases A <;> cases B <;> cases C <;> simp_all
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals
    first
    | rfl
    | exact (hAP hij).elim
    | exact (hAP hij.symm).elim
    | exact (hPQ hij).elim
    | exact (hPQ hij.symm).elim
    | exact (hQB hij).elim
    | exact (hQB hij.symm).elim
    | exact (hAQ hij).elim
    | exact (hAQ hij.symm).elim
    | exact (hPB hij).elim
    | exact (hPB hij.symm).elim
    | exact (hAB hij).elim
    | exact (hAB hij.symm).elim

end DirectedTurn

namespace UnitHexagon

/-- The side that does not touch the center in the indicated sector. -/
theorem center_not_mem_sector_nonradial (H : UnitHexagon n) (k : Fin 6) :
    H.center ∉ (triangleSide (H.sector k) (H.radialEdge k).orientation.cw).vertices := by
  have hlt := H.j_lt_i
  fin_cases k <;> intro hx
  all_goals
    change H.center ∈ ({Vertex.chart n _ _ _ _, Vertex.chart n _ _ _ _} : Finset (Vertex n)) at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    all_goals
      have hj := congrArg (fun p : Vertex n ↦ p.val.1.val) hx
      have hi := congrArg (fun p : Vertex n ↦ p.val.2.val) hx
      dsimp [center, Vertex.chart] at hj hi
      omega

/-- A clockwise turn entering through a radius and winding around the
center belongs to the preceding sector. -/
theorem triangle_eq_previous_sector_of_clockwise_hasCorner (H : UnitHexagon n) {t : DirectedTurn n}
    (k : Fin 6) (hCW : t.IsClockwise) (hCorner : t.HasCorner H.center)
    (hEntry : t.entrySide = H.radialEdge k) : t.triangle = H.sector (k - 1) := by
  have ht : t.triangle ∈ (H.radialEdge k).incidentTriangles := by
    rw [← hEntry, mem_incidentTriangles_iff]
    exact triangleSide_mem_triangleSides _ _
  rw [H.incidentTriangles_radialEdge, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with ht | ht
  · exact ht
  · have hEntryDir : t.entry = (H.radialEdge k).orientation := by
      simpa only [DirectedTurn.entrySide, triangleSide_orientation] using congrArg GridEdge.orientation hEntry
    have hExit : t.exit = (H.radialEdge k).orientation.cw := by
      rw [show t.exit = t.entry.cw from hCW, hEntryDir]
    exact (H.center_not_mem_sector_nonradial k (by
      simpa only [DirectedTurn.exitSide, ht, hExit] using hCorner.2)).elim

/-- An actual clockwise pair with both flanking turns lies in an interior
vertex star, even when the flanking turns have either orientation. -/
theorem exists_radial_sector_of_clockwise_flanked {a p q b : DirectedTurn n}
    (ha : a.Follows p) (hp : p.Follows q) (hb : q.Follows b)
    (hpCW : p.IsClockwise) (hqCW : q.IsClockwise) :
    ∃ (H : UnitHexagon n) (k : Fin 6), q.triangle = H.sector (k - 1) ∧
      q.entrySide = H.radialEdge k ∧ q.exitSide = H.radialEdge (k - 1) ∧
      p.triangle = H.sector k := by
  obtain ⟨x, hxP, hxQ⟩ := DirectedTurn.exists_common_corner_of_clockwise_follow hp hpCW hqCW
  have hA : x ∈ triangleVertices a.triangle := by
    have hx : x ∈ a.exitSide.vertices := by simpa only [ha.1] using hxP.1
    exact mem_triangleVertices_of_mem_triangleSide_vertices hx
  have hB : x ∈ triangleVertices b.triangle := by
    have hx : x ∈ b.entrySide.vertices := by simpa only [← hb.1] using hxQ.2
    exact mem_triangleVertices_of_mem_triangleSide_vertices hx
  let T : Fin 4 → UnitTriangle n := ![a.triangle, p.triangle, q.triangle, b.triangle]
  have hMem : ∀ j, x ∈ triangleVertices (T j) := by
    intro j
    fin_cases j
    · exact hA
    · exact hxP.mem_triangleVertices
    · exact hxQ.mem_triangleVertices
    · exact hB
  have hx := interior_of_four_incident_triangles T (ha.four_triangles_injective hp hb) hMem
  obtain ⟨H, hCenter⟩ := UnitHexagon.exists_center_of_isInterior hx
  obtain ⟨r, hr, _⟩ := hp.exists_rhombus
  have hShared : (rhombusSharedVertices r).1 = H.center ∨ (rhombusSharedVertices r).2 = H.center := by
    simpa only [← hr, ← hCenter, vertices_ofRhombus, Finset.mem_insert,
      Finset.mem_singleton, eq_comm] using hxP.2
  obtain ⟨k, hk⟩ := H.exists_radial_of_shared r hShared
  have hEntry : q.entrySide = H.radialEdge k := by
    rw [← hp.1, ← hr, UnitHexagon.radialEdge, hk]
  have hQT := H.triangle_eq_previous_sector_of_clockwise_hasCorner k hqCW (hCenter ▸ hxQ) hEntry
  have hExit : q.exitSide = H.radialEdge (k - 1) := by
    have hEq : q.entry = (H.radialEdge k).orientation := by
      simpa only [DirectedTurn.entrySide, triangleSide_orientation] using congrArg GridEdge.orientation hEntry
    have hOrient : (H.radialEdge k).orientation.cw = (H.radialEdge (k - 1)).orientation := by
      fin_cases k <;> rfl
    change triangleSide q.triangle q.exit = _
    rw [show q.exit = q.entry.cw from hqCW, hEq, hOrient, hQT]
    exact triangleSide_eq_of_mem_triangleSides (H.radialEdge_mem_sector (k - 1))
  have hPT : p.triangle = H.sector k := by
    have hP : p.triangle ∈ (H.radialEdge k).incidentTriangles := by
      rw [← hEntry, ← hp.1, mem_incidentTriangles_iff]
      exact triangleSide_mem_triangleSides _ _
    rw [H.incidentTriangles_radialEdge, Finset.mem_insert, Finset.mem_singleton] at hP
    exact hP.resolve_left (fun h ↦ hp.2 (h.trans hQT.symm))
  exact ⟨H, k, hQT, hEntry, hExit, hPT⟩

end UnitHexagon

end QtSelection.LR.Hive.Fulton
