import QtSelection.LR.Hive.Fulton.SpliceLocal
import QtSelection.LR.Hive.Fulton.TurnNeighbors

/-!
# Splicing when the final block is a swerve

The final turn has the same exit as the old turn if it revisits its
triangle through the unused side. The first turn cannot be the first
repeated triangle, since either it could have been appended directly
or the old predecessor would have taken a different turn by precedence.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

namespace DirectedTurn

/-- The throughput exiting the first triangle is the negative of the
incoming throughput at the next triangle's common side. -/
theorem Follows.incoming_entry_eq_neg_exit {p q : DirectedTurn n} (hpq : p.Follows q)
    (φ : GridEdge n → ℝ) :
    triangleIncoming φ q.triangle q.entry = -triangleIncoming φ p.triangle p.exit := by
  obtain ⟨r, _, hSides⟩ := rhombus_of_two_incident p.exit_incident
    (hpq.1.symm ▸ q.entry_incident) hpq.2
  obtain ⟨u, hUp⟩ := rhombusTriangles_has_up r
  obtain ⟨d, hDown⟩ := rhombusTriangles_has_down r
  rcases hSides with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · have hP := hp.trans hUp
    have hQ := hq.trans hDown
    rw [hP, hQ]
    simp only [triangleIncoming, ← hP, ← hQ]
    change -φ q.entrySide = -φ p.exitSide
    rw [hpq.1]
  · have hP := hp.trans hDown
    have hQ := hq.trans hUp
    rw [hP, hQ]
    simp only [triangleIncoming, ← hP, ← hQ, neg_neg]
    change φ q.entrySide = φ p.exitSide
    rw [hpq.1]

private theorem first_return_orders : ∀ a i o : EdgeOrientation,
    i ≠ o → a ≠ i → a ≠ o →
    (i = a.ccw ∧ o = a.cw) ∨ (i = a.cw ∧ o = a.ccw) := by decide

private theorem last_return_orders : ∀ b i o : EdgeOrientation,
    i ≠ o → b ≠ i → b ≠ o →
    o = b.ccw ∨ (o = i.ccw ∧ i.cw = b) := by decide

private theorem incoming_sum_zero (φ : GridEdge n → ℝ) (t : UnitTriangle n)
    (hClosed : ∑ d : EdgeOrientation, φ (triangleSide t d) = 0) (a : EdgeOrientation) :
    triangleIncoming φ t a + triangleIncoming φ t a.cw + triangleIncoming φ t a.ccw = 0 := by
  have hSum : ∑ d : EdgeOrientation, triangleIncoming φ t d = 0 := by
    rcases t with u | d
    · exact hClosed
    · simp only [triangleIncoming, Finset.sum_neg_distrib, hClosed, neg_zero]
  cases a <;> norm_num [show (Finset.univ : Finset EdgeOrientation) =
    {.vertical, .horizontal, .diagonal} by decide] at hSum ⊢ <;>
    simp only [EdgeOrientation.cw, EdgeOrientation.ccw] <;> linarith only [hSum]

/-- If the last turn of a swerve is the first return to its triangle,
splicing across the unused entering side leaves that turn unchanged. -/
theorem swerve_last_splice_eq {h : Vertex n → ℝ} {φ : GridEdge n → ℝ} {p q s old : DirectedTurn n}
    (hs : p.Swerve h φ q s) (hTriangle : s.triangle = old.triangle)
    (hNew : s.entry ≠ old.entry) (hNe : s.entry ≠ old.exit) (hOldAllowed : old.Allowed h) :
    s.splice old hNe = s := by
  rcases last_return_orders s.entry old.entry old.exit old.entry_ne_exit hNew hNe with
    hSame | ⟨hOldCCW, hShort⟩
  · exact DirectedTurn.ext (x := s.splice old hNe) (y := s) rfl rfl
      (hSame.trans hs.secondCounterclockwise.symm)
  · exfalso
    apply hOldAllowed hOldCCW
    rw [hShort, ← hTriangle]
    change FlatSide h s.entrySide
    rw [← hs.secondFollows.1]
    exact hs.middleFlat

/-- The clockwise first turn of a swerve cannot be the first return
through its triangle's unused side. The trace used precedent clockwise
single turns at nonflat entrances when they were supported. -/
theorem swerve_first_repeat_impossible {h : Vertex n → ℝ} {φ : GridEdge n → ℝ}
    {p q s old : DirectedTurn n}
    (hs : p.Swerve h φ q s) (hNoDirect : ∀ t, ¬ p.DirectStep h φ t)
    (hClosed : ∀ t : UnitTriangle n, ∑ d : EdgeOrientation, φ (triangleSide t d) = 0)
    (hTriangle : q.triangle = old.triangle) (hNew : q.entry ≠ old.entry)
    (hNe : q.entry ≠ old.exit)
    (hOldClockwiseEnter : old.IsClockwise → 0 < triangleIncoming φ old.triangle old.entry)
    (hOldCounterclockwiseExit : old.IsCounterclockwise → triangleIncoming φ old.triangle old.exit < 0)
    (hBeforeOld : FlatSide h old.entrySide → ∃ v : DirectedTurn n, v.Follows old ∧
      (v.IsClockwise → 0 < triangleIncoming φ v.triangle v.entry) ∧
      (v.IsCounterclockwise → ¬ FlatSide h v.entrySide → 0 < triangleIncoming φ v.triangle v.entry →
        0 ≤ triangleIncoming φ v.triangle v.entry.cw)) : False := by
  have hQExit : q.exit = q.entry.cw := hs.firstClockwise
  have hSEntry : s.entry = q.entry.cw := hs.secondFollows.exit_eq_entry.symm.trans hQExit
  have hSExit : s.exit = q.entry := by
    rw [hs.secondCounterclockwise, hSEntry, EdgeOrientation.ccw_cw]
  rcases first_return_orders q.entry old.entry old.exit old.entry_ne_exit hNew hNe with
    ⟨hOldEntry, hOldExit⟩ | ⟨hOldEntry, hOldExit⟩
  · have hCCW : old.IsCounterclockwise := by
      change old.exit = old.entry.ccw
      rw [hOldExit, hOldEntry, EdgeOrientation.ccw_ccw]
    have hOut : triangleIncoming φ q.triangle q.exit < 0 := by
      rw [hTriangle, hQExit, ← hOldExit]
      exact hOldCounterclockwiseExit hCCW
    exact hNoDirect q ⟨hs.firstFollows, hs.firstAllowed, hs.firstPair, hs.enter, hOut⟩
  · have hCW : old.IsClockwise := by
      change old.exit = old.entry.cw
      rw [hOldExit, hOldEntry, EdgeOrientation.cw_cw]
    have hOldSide : old.entrySide = q.exitSide := by
      change triangleSide old.triangle old.entry = triangleSide q.triangle q.exit
      rw [← hTriangle, hOldEntry, hQExit]
    obtain ⟨v, hv, hVCW, hVPriority⟩ := hBeforeOld (hOldSide.symm ▸ hs.middleFlat)
    have hVT : v.triangle = s.triangle := by
      apply other_triangle_unique old.entry_incident (hv.1 ▸ v.exit_incident)
      · rw [hOldSide, hs.secondFollows.1]
        exact s.entry_incident
      · exact hv.2.symm
      · rw [← hTriangle]
        exact hs.secondFollows.2
    have hVExit : v.exit = q.entry.cw := hv.exit_eq_entry.trans hOldEntry
    rcases v.isClockwise_or_isCounterclockwise with hVC | hVA
    · have hVEntry : v.entry = q.entry := by
        have he : v.entry.cw = q.entry.cw := hVC.symm.trans hVExit
        simpa only [EdgeOrientation.ccw_cw] using congrArg EdgeOrientation.ccw he
      have hx := hVCW hVC
      rw [hVT, hVEntry, ← hSExit] at hx
      exact (not_lt_of_ge hx.le) hs.exit
    · have hVEntry : v.entry = q.entry.ccw := by
        have he : v.entry.ccw = q.entry.cw := hVA.symm.trans hVExit
        simpa only [EdgeOrientation.cw_ccw, EdgeOrientation.cw_cw] using congrArg EdgeOrientation.cw he
      have hVNonflat : ¬ FlatSide h v.entrySide := by
        change ¬ FlatSide h (triangleSide v.triangle v.entry)
        rw [hVT, hVEntry, ← EdgeOrientation.cw_cw q.entry, ← hSEntry]
        exact hs.secondAllowed hs.secondCounterclockwise
      have hVB : triangleIncoming φ s.triangle q.entry.cw < 0 := by
        rw [← hVT, ← hVExit, ← neg_pos]
        rw [← hv.incoming_entry_eq_neg_exit]
        exact hOldClockwiseEnter hCW
      have hVA' : triangleIncoming φ s.triangle q.entry < 0 := by
        rw [← hSExit]
        exact hs.exit
      have hVIn : 0 < triangleIncoming φ v.triangle v.entry := by
        rw [hVT, hVEntry]
        have hSum := incoming_sum_zero φ s.triangle (hClosed _) q.entry
        linarith only [hSum, hVB, hVA']
      have hChosen := hVPriority hVA hVNonflat hVIn
      rw [hVT, hVEntry, EdgeOrientation.cw_ccw] at hChosen
      exact (not_lt_of_ge hChosen) hVA'

end DirectedTurn

end QtSelection.LR.Hive.Fulton
