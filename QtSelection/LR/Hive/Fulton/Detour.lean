import QtSelection.LR.Hive.Fulton.TurnTrace

/-!
# Local detours in the subdivided hive graph

A counterclockwise turn uses the two sides at an acute corner of the
rhombus across the third side. If that rhombus is flat, the turn can be
replaced geometrically by two turns crossing the short edge and leaving
through the opposite parallel side. Its entrance and exit are supported
even if the intermediate edge has zero throughput.
-/

namespace QtSelection.LR.Hive.Saturation.EdgeOrientation

/-- The next orientation for a counterclockwise turn in a unit triangle. -/
def ccw : EdgeOrientation → EdgeOrientation
  | .vertical => .horizontal
  | .horizontal => .diagonal
  | .diagonal => .vertical

/-- The next orientation for a clockwise turn in a unit triangle. -/
def cw : EdgeOrientation → EdgeOrientation
  | .vertical => .diagonal
  | .horizontal => .vertical
  | .diagonal => .horizontal

@[simp] theorem ccw_cw (a : EdgeOrientation) : a.cw.ccw = a := by cases a <;> rfl
@[simp] theorem cw_ccw (a : EdgeOrientation) : a.ccw.cw = a := by cases a <;> rfl
@[simp] theorem cw_cw (a : EdgeOrientation) : a.cw.cw = a.ccw := by cases a <;> rfl
theorem ccw_ccw (a : EdgeOrientation) : a.ccw.ccw = a.cw := by cases a <;> rfl
@[simp] theorem ccw_ne_self (a : EdgeOrientation) : a.ccw ≠ a := by cases a <;> decide
@[simp] theorem cw_ne_self (a : EdgeOrientation) : a.cw ≠ a := by cases a <;> decide

theorem cases_ne {a b : EdgeOrientation} (h : b ≠ a) : b = a.cw ∨ b = a.ccw := by
  exact (show ∀ a b : EdgeOrientation, b ≠ a → b = a.cw ∨ b = a.ccw by decide) a b h

end QtSelection.LR.Hive.Saturation.EdgeOrientation

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

namespace DirectedTurn

def IsClockwise (t : DirectedTurn n) : Prop := t.exit = t.entry.cw
def IsCounterclockwise (t : DirectedTurn n) : Prop := t.exit = t.entry.ccw

theorem isClockwise_or_isCounterclockwise (t : DirectedTurn n) :
    t.IsClockwise ∨ t.IsCounterclockwise := EdgeOrientation.cases_ne t.entry_ne_exit.symm

/-- A side is flat when the rhombus across it exists and its slack is zero. -/
def FlatSide (h : Vertex n → ℝ) (e : GridEdge n) : Prop :=
  ∃ r, e.dualRhombus = some r ∧ rhombusSlack r h = 0

/-- The single-turn restriction at flat rhombi. -/
def Allowed (h : Vertex n → ℝ) (t : DirectedTurn n) : Prop :=
  t.IsCounterclockwise → ¬ FlatSide h (triangleSide t.triangle t.entry.cw)

/-- The two-turn restriction across the common side of successive turns. -/
def AllowedPair (h : Vertex n → ℝ) (p q : DirectedTurn n) : Prop :=
  p.IsClockwise → q.IsClockwise → ¬ FlatSide h p.exitSide

end DirectedTurn

/-- Rhombus slack is the negative sum of the two incoming throughputs at
the entrances of the counterclockwise acute turns. -/
theorem rhombusSlack_eq_neg_acute_incoming (f : Vertex n → ℝ) (r : RhombusIndex n) :
    let a := (GridEdge.ofRhombus r).orientation.ccw
    let φ := fun e : GridEdge n ↦ e.signedLabel f
    rhombusSlack r f = -(triangleIncoming φ (rhombusTriangles r).1 a +
      triangleIncoming φ (rhombusTriangles r).2 a) := by
  dsimp only
  rw [rhombusSlack_eq_cornerLabels]
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hi⟩))
  · let r : RhombusIndex n := .inl ⟨(j, i), hji⟩
    change f (rhombusSharedVertices r).1 + f (rhombusSharedVertices r).2 -
      (f (rhombusOppositeVertices r).1 + f (rhombusOppositeVertices r).2) =
        -((f (rhombusOppositeVertices r).1 - f (rhombusSharedVertices r).1) -
          (f (rhombusSharedVertices r).2 - f (rhombusOppositeVertices r).2))
    ring
  · have hj : (j : ℕ) < i := hji
    have hPred : (i : ℕ) - 1 + 1 = i := by omega
    let r : RhombusIndex n := .inr (.inl ⟨(j, i), hji⟩)
    have hDown : triangleIncoming (fun e : GridEdge n ↦ e.signedLabel f) (rhombusTriangles r).2
        .horizontal = -(f (rhombusSharedVertices r).1 - f (rhombusOppositeVertices r).2) := by
      change -(f (Vertex.chart n ((j : ℕ) + 1) ((i : ℕ) - 1 + 1) (by omega) (by omega)) -
        f (Vertex.chart n j ((i : ℕ) - 1 + 1) (by omega) (by omega))) =
        -(f (Vertex.chart n ((j : ℕ) + 1) i (by omega) (by omega)) -
          f (Vertex.chart n j i (by omega) (by omega)))
      simp only [hPred]
    change f (rhombusSharedVertices r).1 + f (rhombusSharedVertices r).2 -
      (f (rhombusOppositeVertices r).1 + f (rhombusOppositeVertices r).2) =
        -((f (rhombusOppositeVertices r).1 - f (rhombusSharedVertices r).2) +
          triangleIncoming (fun e : GridEdge n ↦ e.signedLabel f) (rhombusTriangles r).2 .horizontal)
    rw [hDown]
    ring
  · let r : RhombusIndex n := .inr (.inr ⟨⟨(j, i), hji⟩, hi⟩)
    change f (rhombusSharedVertices r).1 + f (rhombusSharedVertices r).2 -
      (f (rhombusOppositeVertices r).1 + f (rhombusOppositeVertices r).2) =
        -((f (rhombusOppositeVertices r).1 - f (rhombusSharedVertices r).2) -
          (f (rhombusSharedVertices r).1 - f (rhombusOppositeVertices r).2))
    ring

/-- The supported entrance of a blocked acute turn can be joined to a
supported exit across the opposite perimeter of the tight rhombus. -/
theorem exists_opposite_detour {h f : Vertex n → ℝ}
    (hFeasible : ∀ r, rhombusSlack r h = 0 → 0 ≤ rhombusSlack r f)
    (t : DirectedTurn n)
    (hFlat : DirectedTurn.FlatSide h (triangleSide t.triangle t.entry.cw))
    (hEnter : 0 < triangleIncoming (fun e : GridEdge n ↦ e.signedLabel f) t.triangle t.entry) :
    ∃ p q : DirectedTurn n, p.triangle = t.triangle ∧ p.entry = t.entry ∧
      p.IsClockwise ∧ q.IsCounterclockwise ∧ p.Follows q ∧ q.exit = t.entry ∧
      DirectedTurn.FlatSide h p.exitSide ∧
      triangleIncoming (fun e : GridEdge n ↦ e.signedLabel f) q.triangle q.exit < 0 := by
  obtain ⟨r, he, hr⟩ := hFlat
  have hShort : GridEdge.ofRhombus r = triangleSide t.triangle t.entry.cw :=
    GridEdge.ofRhombus_of_dualRhombus he
  have hD : (GridEdge.ofRhombus r).orientation = t.entry.cw := by
    rw [hShort, triangleSide_orientation]
  have hMem := (mem_incidentTriangles_iff _ _).mpr (triangleSide_mem_triangleSides t.triangle t.entry.cw)
  rw [incidentTriangles_of_dualRhombus he, Finset.mem_insert, Finset.mem_singleton] at hMem
  have hUp := triangleSide_eq_of_mem_triangleSides (shortEdge_mem_triangleSides r).1
  have hDown := triangleSide_eq_of_mem_triangleSides (shortEdge_mem_triangleSides r).2
  rw [hD] at hUp hDown
  have hSides : (rhombusTriangles r).1 ≠ (rhombusTriangles r).2 := by
    obtain ⟨a, ha⟩ := rhombusTriangles_has_up r
    obtain ⟨b, hb⟩ := rhombusTriangles_has_down r
    rw [ha, hb]
    exact Sum.inl_ne_inr
  let φ := fun e : GridEdge n ↦ e.signedLabel f
  have hSum := rhombusSlack_eq_neg_acute_incoming f r
  dsimp only at hSum
  rw [hD, EdgeOrientation.ccw_cw] at hSum
  let p : DirectedTurn n := ⟨t.triangle, t.entry, t.entry.cw, (EdgeOrientation.cw_ne_self _).symm⟩
  have hLoc (u : UnitTriangle n) (hOther : t.triangle ≠ u)
      (hEntry : triangleSide u t.entry.cw = GridEdge.ofRhombus r)
      (hExit : triangleIncoming φ u t.entry < 0) :
      ∃ p q : DirectedTurn n, p.triangle = t.triangle ∧ p.entry = t.entry ∧
        p.IsClockwise ∧ q.IsCounterclockwise ∧ p.Follows q ∧ q.exit = t.entry ∧
        DirectedTurn.FlatSide h p.exitSide ∧ triangleIncoming φ q.triangle q.exit < 0 := by
    let q : DirectedTurn n := ⟨u, t.entry.cw, t.entry, EdgeOrientation.cw_ne_self _⟩
    refine ⟨p, q, rfl, rfl, rfl, (EdgeOrientation.ccw_cw t.entry).symm,
      ⟨hShort.symm.trans hEntry.symm, hOther⟩, rfl, ⟨r, he, hr⟩, hExit⟩
  have hVar := hFeasible r hr
  rcases hMem with h | h
  · apply hLoc _ (fun heq ↦ hSides (h.symm.trans heq)) hDown
    rw [← h] at hSum
    linarith only [hSum, hVar, hEnter]
  · apply hLoc _ (fun heq ↦ hSides.symm (h.symm.trans heq)) hUp
    rw [← h] at hSum
    linarith only [hSum, hVar, hEnter]

/-- After a supported clockwise turn across a flat side, the next
counterclockwise exit is supported. It uses the parallel side opposite
the preceding turn's supported entrance. -/
theorem counterclockwise_exit_supported_across_flat {h f : Vertex n → ℝ}
    (hFeasible : ∀ r, rhombusSlack r h = 0 → 0 ≤ rhombusSlack r f)
    {p t : DirectedTurn n} (hFollow : p.Follows t) (hCW : p.IsClockwise)
    (hFlat : DirectedTurn.FlatSide h p.exitSide)
    (hIn : 0 < triangleIncoming (fun e : GridEdge n ↦ e.signedLabel f) p.triangle p.entry) :
    triangleIncoming (fun e : GridEdge n ↦ e.signedLabel f) t.triangle t.entry.ccw < 0 := by
  obtain ⟨r, he, hr⟩ := hFlat
  have hD : (GridEdge.ofRhombus r).orientation = p.exit := by
    rw [GridEdge.ofRhombus_of_dualRhombus he]
    exact triangleSide_orientation _ _
  have hE : p.exit = t.entry := by
    have heq := congrArg GridEdge.orientation hFollow.1
    simpa only [DirectedTurn.exitSide, DirectedTurn.entrySide, triangleSide_orientation] using heq
  have hFirst : p.entry = t.entry.ccw := by
    change p.exit = p.entry.cw at hCW
    rw [← hE, hCW, EdgeOrientation.ccw_cw]
  have hP : p.triangle ∈ (p.exitSide).incidentTriangles :=
    (mem_incidentTriangles_iff _ _).mpr (triangleSide_mem_triangleSides _ _)
  have hT : t.triangle ∈ (p.exitSide).incidentTriangles := by
    rw [hFollow.1, mem_incidentTriangles_iff]
    exact triangleSide_mem_triangleSides _ _
  rw [incidentTriangles_of_dualRhombus he, Finset.mem_insert, Finset.mem_singleton] at hP hT
  have hSum := rhombusSlack_eq_neg_acute_incoming f r
  dsimp only at hSum
  rw [hD, hE] at hSum
  rw [hFirst] at hIn
  have hNonneg := hFeasible r hr
  rcases hP with hp | hp
  · have ht := hT.resolve_left fun h' ↦ hFollow.2 (hp.trans h'.symm)
    rw [← hp, ← ht] at hSum
    linarith only [hSum, hNonneg, hIn]
  · have ht := hT.resolve_right fun h' ↦ hFollow.2 (hp.trans h'.symm)
    rw [← hp, ← ht] at hSum
    linarith only [hSum, hNonneg, hIn]

end QtSelection.LR.Hive.Fulton
