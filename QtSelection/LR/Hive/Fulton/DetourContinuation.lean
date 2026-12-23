import QtSelection.LR.Hive.Fulton.DetourStar

/-!
# Continuation through an interior lattice star

If a direct clockwise continuation is blocked across a flat incoming
side, the supported counterclockwise exit is available. If the acute
turn is blocked, a two-turn detour has a supported exit on the opposite
side. The flat-trapezoid restrictions control the two possible conflicts
between these turns and the already traversed part of the path.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

namespace DirectedTurn

/-- The prefix contains a compatible preceding turn, or begins at a
nonflat side. -/
def HasPredecessorOrNonflatStart (h : Vertex n → ℝ) (t : DirectedTurn n) : Prop :=
  ¬ FlatSide h t.entrySide ∨ ∃ p : DirectedTurn n, p.Follows t ∧ p.Allowed h ∧ p.AllowedPair h t

end DirectedTurn

/-- One admissible step from the last turn in a trace. A detour consists
of a clockwise turn and a counterclockwise turn across a flat side. -/
inductive AllowedContinuation (h : Vertex n → ℝ) (φ : GridEdge n → ℝ)
    (p : DirectedTurn n) : Prop where
  | single (q : DirectedTurn n) (hFollow : p.Follows q) (hTurn : q.Allowed h)
      (hPair : p.AllowedPair h q) (hSupport : q.Supported φ)
  | detour (q s : DirectedTurn n) (hFollow : p.Follows q) (hNext : q.Follows s)
      (hTurn : q.Allowed h) (hLast : s.Allowed h) (hPair : p.AllowedPair h q)
      (hMiddle : q.AllowedPair h s) (hCW : q.IsClockwise) (hCCW : s.IsCounterclockwise)
      (hFlat : DirectedTurn.FlatSide h q.exitSide)
      (hEnter : 0 < triangleIncoming φ q.triangle q.entry)
      (hExit : triangleIncoming φ s.triangle s.exit < 0)

private theorem ccw_ne_cw (a : EdgeOrientation) : a.ccw ≠ a.cw := by cases a <;> decide

/-- Supported entry admits a direct turn or swerve once the only two
flat-side obstructions are excluded. -/
theorem exists_allowed_continuation_of_guards {h f : Vertex n → ℝ}
    (hFeasible : ∀ r, rhombusSlack r h = 0 → 0 ≤ rhombusSlack r f)
    {p t : DirectedTurn n} (hFollow : p.Follows t)
    (hIn : 0 < triangleIncoming (fun e : GridEdge n ↦ e.signedLabel f) t.triangle t.entry)
    (hPreviousSupport : p.IsClockwise →
      0 < triangleIncoming (fun e : GridEdge n ↦ e.signedLabel f) p.triangle p.entry)
    (hGuard : DirectedTurn.FlatSide h p.exitSide →
      DirectedTurn.FlatSide h (triangleSide t.triangle t.entry.cw) → ¬ p.IsClockwise)
    (hExitGuard : ∀ {q s : DirectedTurn n}, q.triangle = t.triangle → q.entry = t.entry →
      q.IsClockwise → s.IsCounterclockwise → q.Follows s → s.exit = t.entry →
      DirectedTurn.FlatSide h q.exitSide →
      ¬ DirectedTurn.FlatSide h (triangleSide s.triangle s.entry.cw)) :
    AllowedContinuation h (fun e : GridEdge n ↦ e.signedLabel f) p := by
  let φ := fun e : GridEdge n ↦ e.signedLabel f
  have hDirect {d : EdgeOrientation} (hd : d ≠ t.entry) (hOut : triangleIncoming φ t.triangle d < 0)
      (hAcute : d = t.entry.ccw → ¬ DirectedTurn.FlatSide h (triangleSide t.triangle t.entry.cw))
      (hPair : p.IsClockwise → d = t.entry.cw → ¬ DirectedTurn.FlatSide h p.exitSide) :
      AllowedContinuation h φ p := by
    let q : DirectedTurn n := ⟨t.triangle, t.entry, d, hd.symm⟩
    refine .single q hFollow ?_ hPair ⟨hIn, hOut⟩
    intro he
    change ¬ DirectedTurn.FlatSide h (triangleSide t.triangle t.entry.cw)
    exact hAcute he
  by_cases hFlat : DirectedTurn.FlatSide h (triangleSide t.triangle t.entry.cw)
  · have hNotPair (hp : p.IsClockwise) : ¬ DirectedTurn.FlatSide h p.exitSide :=
      fun hf ↦ hGuard hf hFlat hp
    by_cases hCW : triangleIncoming φ t.triangle t.entry.cw < 0
    · exact hDirect (EdgeOrientation.cw_ne_self _) hCW
        (fun he ↦ (ccw_ne_cw t.entry he.symm).elim) (fun hp _ ↦ hNotPair hp)
    · obtain ⟨q, s, hQ, hQEntry, hQCW, hSCCW, hQS, hSExit, hMiddle, hOut⟩ :=
        exists_opposite_detour hFeasible t hFlat hIn
      have hSAllowed : s.Allowed h := by
        intro _
        exact hExitGuard hQ hQEntry hQCW hSCCW hQS hSExit hMiddle
      have hQNotCCW : ¬ q.IsCounterclockwise :=
        fun hCCW ↦ ccw_ne_cw q.entry (hCCW.symm.trans hQCW)
      have hSNotCW : ¬ s.IsClockwise :=
        fun hCW ↦ ccw_ne_cw s.entry (hSCCW.symm.trans hCW)
      have hPQ : p.Follows q := by
        simpa only [DirectedTurn.Follows, DirectedTurn.entrySide, hQ, hQEntry] using hFollow
      refine .detour q s hPQ hQS (fun hBad ↦ (hQNotCCW hBad).elim) hSAllowed
        (fun hp _ ↦ hNotPair hp) (fun _ hs ↦ (hSNotCW hs).elim) hQCW hSCCW hMiddle ?_ hOut
      rwa [hQ, hQEntry]
  · by_cases hBlocked : p.IsClockwise ∧ DirectedTurn.FlatSide h p.exitSide
    · have hOut := counterclockwise_exit_supported_across_flat hFeasible hFollow hBlocked.1
        hBlocked.2 (hPreviousSupport hBlocked.1)
      exact hDirect (EdgeOrientation.ccw_ne_self _) hOut (fun _ ↦ hFlat)
        (fun _ he ↦ (ccw_ne_cw t.entry he).elim)
    · obtain ⟨d, hd, hOut⟩ := exists_exiting_triangleSide_of_pos_incoming φ t.triangle
        (sum_signedLabel_triangleSide f t.triangle) t.entry hIn
      exact hDirect hd hOut (fun _ ↦ hFlat) (fun hp _ he ↦ hBlocked ⟨hp, he⟩)

namespace UnitHexagon

private theorem prev_opposite_prev : ∀ k : Fin 6, k - 1 + 3 - 1 = k + 1 := by decide
private theorem twice_prev_opposite_prev : ∀ k : Fin 6, k - 1 - 1 + 3 - 1 = k := by decide

@[simp] theorem flatSide_radialEdge (H : UnitHexagon n) (h : Vertex n → ℝ) (k : Fin 6) :
    DirectedTurn.FlatSide h (H.radialEdge k) ↔ rhombusSlack (H.radial k) h = 0 := by
  simp [DirectedTurn.FlatSide, radialEdge]

private theorem predecessor_triangle {H : UnitHexagon n} {k : Fin 6} {p t : DirectedTurn n}
    (hFollow : p.Follows t) (hT : t.triangle = H.sector (k - 1))
    (hEntry : t.entrySide = H.radialEdge k) : p.triangle = H.sector k := by
  have hMem : p.triangle ∈ (H.radialEdge k).incidentTriangles := by
    rw [← hEntry, ← hFollow.1, mem_incidentTriangles_iff]
    exact triangleSide_mem_triangleSides _ _
  rw [H.incidentTriangles_radialEdge, Finset.mem_insert, Finset.mem_singleton] at hMem
  exact hMem.resolve_left fun he ↦ hFollow.2 (he.trans hT.symm)

/-- A clockwise predecessor with a preceding compatible turn cannot face
both a flat exit edge and the flat third edge of the next triangle. -/
theorem not_clockwise_predecessor_at_two_flat_sides (H : UnitHexagon n) (k : Fin 6)
    {h : Vertex n → ℝ} (hh : RhombusConcave h)
    (hThird : rhombusSlack (H.radial (k - 1)) h = 0)
    (hEntry : rhombusSlack (H.radial k) h = 0)
    {p s : DirectedTurn n} (hP : p.triangle = H.sector k) (hExit : p.exitSide = H.radialEdge k)
    (hFollow : s.Follows p) (hAllow : s.Allowed h)
    (hPre : s.HasPredecessorOrNonflatStart h) : ¬ p.IsClockwise := by
  intro hCW
  have hExitDir : p.exit = (H.radialEdge k).orientation := by
    simpa only [DirectedTurn.exitSide, triangleSide_orientation] using congrArg GridEdge.orientation hExit
  have hEntryDir : p.entry = (H.radialEdge (k + 1)).orientation := by
    change p.exit = p.entry.cw at hCW
    rw [← H.radialEdge_orientation_ccw, ← hExitDir, hCW, EdgeOrientation.ccw_cw]
  have hPEntry : p.entrySide = H.radialEdge (k + 1) := by
    change triangleSide p.triangle p.entry = _
    rw [hP, hEntryDir]
    exact triangleSide_eq_of_mem_triangleSides (H.next_radialEdge_mem_sector k)
  have hS : s.triangle = H.sector (k + 1) :=
    H.predecessor_triangle hFollow (by rwa [add_sub_cancel_right _ (1 : Fin 6)]) hPEntry
  have hSExit := hFollow.1.trans hPEntry
  apply H.no_allowed_exit_at_opposite_flat_pair (k - 1) hh hThird
    (by rwa [sub_add_cancel _ (1 : Fin 6)]) (t := s) _ _ hAllow hPre
  · rwa [prev_opposite_prev]
  · rwa [prev_opposite_prev]

/-- The last acute turn of the opposite-side detour is permitted if the
previous turn came from a valid prefix. -/
theorem not_flat_third_at_detour_exit (H : UnitHexagon n) (k : Fin 6)
    {h : Vertex n → ℝ} (hh : RhombusConcave h)
    (hThird : rhombusSlack (H.radial (k - 1)) h = 0)
    {p : DirectedTurn n} (hP : p.triangle = H.sector k) (hExit : p.exitSide = H.radialEdge k)
    (hAllow : p.Allowed h) (hPre : p.HasPredecessorOrNonflatStart h) :
    ¬ DirectedTurn.FlatSide h (H.radialEdge (k - 1 - 1)) := by
  intro hBlocked
  have hBack : ∀ k : Fin 6, k - 1 - 1 + 1 = k - 1 := by decide
  have hBlocked' := (H.flatSide_radialEdge h (k - 1 - 1)).mp hBlocked
  exact H.no_allowed_exit_at_opposite_flat_pair (k - 1 - 1) hh hBlocked'
    (by rwa [hBack]) (by rwa [twice_prev_opposite_prev]) (by rwa [twice_prev_opposite_prev]) hAllow hPre

end UnitHexagon

end QtSelection.LR.Hive.Fulton
