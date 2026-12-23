import QtSelection.LR.Hive.Fulton.BlackSpliceReadback
import QtSelection.LR.Hive.Fulton.DetourExtension
import QtSelection.LR.Hive.Fulton.SpliceSwerve
import QtSelection.LR.Hive.Fulton.WhiteSplice

/-!
# An inward hive direction yields a flat-preserving cycle

Follow the preferred turns to the first repeated vertex. Returning
to the initial side closes the trace across a nonflat side. Returning
to a triangle joins the new entrance to the previously used exit.
The local splice lemmas preserve all flat-rhombus conditions there.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation SimpleGraph

variable {n : ℕ}

namespace DirectedTurn

private theorem flat_preserving_triangle_splice {h : Vertex n → ℝ} {a : TurnVertex n}
    {p q old : DirectedTurn n} {w : (turnGraph n).Walk a (.inl p.exitSide)}
    (hFollow : p.Follows q) (hMem : .inr q.triangle ∈ w.support) (hPath : w.IsPath)
    (hc : (triangleReturnCycle w hFollow hMem).IsCycle)
    (hLast : p.Occurs w) (hOld : old.Occurs w) (hTriangle : q.triangle = old.triangle)
    (hNe : q.entry ≠ old.exit)
    (hTurn : ∀ t : DirectedTurn n, t.Occurs w → t.Allowed h)
    (hPair : ∀ t u : DirectedTurn n, t.OccursAdjacent u w → t.AllowedPair h u)
    (hSplice : (q.splice old hNe).Allowed h)
    (hEnter : p.AllowedPair h (q.splice old hNe))
    (hExit : ∀ t : DirectedTurn n, old.OccursAdjacent t w → old.Follows t →
      (q.splice old hNe).Follows t → (q.splice old hNe).AllowedPair h t) :
    ∀ r, rhombusSlack r h = 0 → 0 ≤ intRhombusSlack r (cyclePotential (triangleReturnCycle w hFollow hMem)) := by
  let s := q.splice old hNe
  have classify (t : DirectedTurn n) (ht : t.OccursCyclically (triangleReturnCycle w hFollow hMem) hc.not_nil) :
      t.Occurs w ∨ t = s :=
    occursCyclically_triangleReturnCycle hPath hFollow hMem hOld hTriangle hNe hc.not_nil ht
  apply flat_preserving_of_allowed_cycle hc
  · intro t ht
    rcases classify t ht with hl | rfl
    · exact hTurn t hl
    · exact hSplice
  · intro t u ht hu hTU
    rcases classify t ht with hT | rfl <;> rcases classify u hu with hU | rfl
    · exact hPair t u (occursAdjacent_of_follows_of_path hPath hT hU hTU)
    · have he : t.exitSide = p.exitSide := hTU.1.trans hFollow.1.symm
      have hMap : (w.darts.map (·.snd)).Nodup := by
        rw [Walk.map_snd_darts]
        exact hPath.support_nodup.tail
      have hDEq : t.exitDart = p.exitDart :=
        List.inj_on_of_nodup_map hMap hT.exitDart_mem hLast.exitDart_mem (congrArg Sum.inl he)
      have hTEq := eq_of_occurs_same_triangle_of_path hPath hT hLast
        (Sum.inr.inj (congrArg (fun d : (turnGraph n).Dart ↦ d.fst) hDEq))
      rwa [hTEq]
    · have hSide : s.exitSide = old.exitSide := by
        change triangleSide q.triangle old.exit = triangleSide old.triangle old.exit
        rw [hTriangle]
      have hOldNext : old.Follows u := ⟨hSide.symm.trans hTU.1, fun he ↦ hTU.2 (hTriangle.trans he)⟩
      exact hExit u (occursAdjacent_of_follows_of_path hPath hOld hU hOldNext) hOldNext hTU
    · exact (hTU.2 rfl).elim

end DirectedTurn

namespace PreferredTrace

open DirectedTurn

private abbrev variation (f : Vertex n → ℝ) (e : GridEdge n) : ℝ := e.signedLabel f

/-- Closing the first preferred return produces a simple cycle whose
potential is nondecreasing at every flat rhombus. -/
theorem ClassifiedRepeat.exists_flat_preserving_cycle {h f : Vertex n → ℝ} {first : DirectedTurn n}
    (hr : ClassifiedRepeat h (variation f) first) (hh : RhombusConcave h)
    (hFeasible : ∀ r, rhombusSlack r h = 0 → 0 ≤ rhombusSlack r f) :
    ∃ (a : TurnVertex n) (c : (turnGraph n).Walk a a), c.IsCycle ∧
      ∀ r, rhombusSlack r h = 0 → 0 ≤ intRhombusSlack r (cyclePotential c) := by
  cases hr with
  | @single p q w ht hPath hq hPriority hReturn =>
    have ext := PreferredTrace.single ht hq hPriority
    cases hReturn with
    | initialSide _ hClose hc =>
      exact ⟨_, initialSideReturnCycle w hq.1 hClose, hc,
        flat_preserving_of_initialSideReturn hClose ext hc ht.initial_turn_initialized.nonflat⟩
    | triangle hMem hc =>
      obtain ⟨old, hOldTriangle, hOld⟩ := ht.exists_occurs_at_triangle q.triangle hMem
      have hTriangle := hOldTriangle.symm
      obtain ⟨hNew, hNe⟩ := returning_entry_ne_old_sides hPath hq.1 ht.darts_getLast hOld hTriangle
      have hRec := ht.recorded_of_occurs hOld
      have hLocal : (q.splice old hNe).Allowed h ∧ p.AllowedPair h (q.splice old hNe) ∧
          (∀ t : DirectedTurn n, old.OccursAdjacent t w → old.Follows t →
            (q.splice old hNe).Follows t → (q.splice old hNe).AllowedPair h t) := by
        rcases q.isClockwise_or_isCounterclockwise with hCW | hCCW
        · have he := splice_eq_of_clockwise hTriangle hCW hq.2.2.2 hRec.clockwiseEnter hNew hNe
          refine ⟨?_, ?_, ?_⟩
          · rw [he]; exact hq.2.1
          · rw [he]; exact hq.2.2.1
          · intro t hAdjacent hOldNext hNext
            rw [he] at hNext ⊢
            have hOldPair := ht.recordedPair_of_occursAdjacent hAdjacent
            have hNextRec := ht.recorded_of_occurs
              (List.IsInfix.trans (show [t.entryDart, t.exitDart] <:+:
                [old.entryDart, old.exitDart, t.entryDart, t.exitDart] from
                  ⟨[old.entryDart, old.exitDart], [], by simp⟩) hAdjacent)
            exact clockwise_splice_allowedPair hFeasible hCW hOldNext hNext hq.2.2.2
              hNextRec.clockwiseEnter (fun hFlat ↦ ext.terminal_guard hh hNext hFlat hCW)
              hOldPair.preference
        · have hChoice := splice_of_counterclockwise hTriangle hCCW hRec.allowed hq.2.1 hq.2.2.2
            hRec.counterclockwiseExit hNew hNe
          exact ⟨hChoice.1, hChoice.2.2.1 p hq.1, fun t _ _ _ ↦ hChoice.2.2.2 t⟩
      exact ⟨_, triangleReturnCycle w hq.1 hMem, hc,
        flat_preserving_triangle_splice hq.1 hMem hPath hc ht.last_occurs hOld hTriangle hNe
          (fun t ht' ↦ (ht.recorded_of_occurs ht').allowed)
          (fun t u hAdj ↦ (ht.recordedPair_of_occursAdjacent hAdj).allowedPair)
          hLocal.1 hLocal.2.1 hLocal.2.2⟩
  | @firstDetour p q s w ht hPath hs hNoDirect hReturn =>
    cases hReturn with
    | initialSide _ hClose _ =>
      exact (ht.initial_turn_initialized.nonflat (hClose ▸ hs.middleFlat)).elim
    | triangle hMem _ =>
      obtain ⟨old, hOldTriangle, hOld⟩ := ht.exists_occurs_at_triangle q.triangle hMem
      have hTriangle := hOldTriangle.symm
      obtain ⟨hNew, hNe⟩ := returning_entry_ne_old_sides hPath hs.firstFollows ht.darts_getLast hOld hTriangle
      have hOldRec := ht.recorded_of_occurs hOld
      exfalso
      apply swerve_first_repeat_impossible hs hNoDirect (sum_signedLabel_triangleSide f) hTriangle hNew hNe
        hOldRec.clockwiseEnter hOldRec.counterclockwiseExit
      intro hFlat
      obtain ⟨t, hT, hPair⟩ := ht.preceding_of_occurs_of_flat hOld hFlat
      have hRec := ht.recorded_of_occurs hT
      exact ⟨t, (ht.recordedPair_of_occursAdjacent hPair).follows, hRec.clockwiseEnter, hRec.priority⟩
  | @secondDetour p q s w ht hs hNoDirect hPath hReturn =>
    have ext := PreferredTrace.detour ht hs hNoDirect
    let v := appendFollower w hs.firstFollows
    cases hReturn with
    | initialSide _ hClose hc =>
      exact ⟨_, initialSideReturnCycle v hs.secondFollows hClose, hc,
        flat_preserving_of_initialSideReturn hClose ext hc ht.initial_turn_initialized.nonflat⟩
    | triangle hMem hc =>
      have hEarlier : .inr s.triangle ∈ w.support := by
        have hM := hMem
        rw [support_appendFollower, List.mem_append] at hM
        refine hM.resolve_right ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq]
        exact fun he ↦ hs.secondFollows.2 (Sum.inr.inj he).symm
      obtain ⟨old, hOldTriangle, hOldEarlier⟩ := ht.exists_occurs_at_triangle s.triangle hEarlier
      have hOld := hOldEarlier.mono (subwalk_appendFollower w hs.firstFollows)
      have hTriangle := hOldTriangle.symm
      have hLast : v.darts.getLast? = some q.exitDart := by simp [v]
      obtain ⟨hNew, hNe⟩ := returning_entry_ne_old_sides hPath hs.secondFollows hLast hOld hTriangle
      have he := swerve_last_splice_eq hs hTriangle hNew hNe (ht.recorded_of_occurs hOldEarlier).allowed
      have hSub := subwalk_appendFollower v hs.secondFollows
      refine ⟨_, triangleReturnCycle v hs.secondFollows hMem, hc,
        flat_preserving_triangle_splice hs.secondFollows hMem hPath hc
          (occurs_appendFollower w hs.firstFollows) hOld hTriangle hNe
          (fun t hT ↦ (ext.recorded_of_occurs (hT.mono hSub)).allowed)
          (fun t u hTU ↦ (ext.recordedPair_of_occursAdjacent (hTU.mono hSub)).allowedPair)
          ?_ ?_ ?_⟩
      · rw [he]
        exact hs.secondAllowed
      · rw [he]
        exact hs.secondPair
      · intro t _ _ _
        rw [he]
        exact fun hCW ↦ (not_isClockwise_of_isCounterclockwise hs.secondCounterclockwise hCW).elim

end PreferredTrace

/-- A feasible inward variation with some negative coordinate yields
a simple cycle that preserves every flat rhombus under unit addition. -/
theorem exists_flat_preserving_cycle_of_negative_direction {h f : Vertex n → ℝ}
    (hh : RhombusConcave h) (hBorder : ∀ p, ¬ IsInterior p → f p = 0) (hNegative : ∃ p, f p < 0)
    (hFeasible : ∀ r, rhombusSlack r h = 0 → 0 ≤ rhombusSlack r f) :
    ∃ (a : TurnVertex n) (c : (turnGraph n).Walk a a), c.IsCycle ∧
      ∀ r, rhombusSlack r h = 0 → 0 ≤ intRhombusSlack r (cyclePotential c) := by
  obtain ⟨_, hRepeat⟩ := exists_first_repeat_of_negative_direction hh hBorder hNegative hFeasible
  exact hRepeat.classify.exists_flat_preserving_cycle hh hFeasible

end QtSelection.LR.Hive.Fulton
