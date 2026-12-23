import QtSelection.LR.Hive.Fulton.FirstRepeatCycle
import QtSelection.LR.Hive.Fulton.PreservingCycle
import QtSelection.LR.Hive.Fulton.TurnPairReadback

/-!
# Preserving cycles closed at their first side

Returning to the initial side retains all turns of the trace. The only
new consecutive pair crosses the initial side, which is nonflat by the
initialization.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation SimpleGraph

variable {n : ℕ}

/-- Extending a preferred trace keeps its initialization certificate. -/
theorem PreferredTrace.initial_turn_initialized {h : Vertex n → ℝ} {φ : GridEdge n → ℝ}
    {first last : DirectedTurn n}
    {w : (turnGraph n).Walk (.inl first.entrySide) (.inl last.exitSide)}
    (ht : PreferredTrace h φ first last w) : first.Initialized h φ := by
  induction ht with
  | initial hFirst => exact hFirst
  | single _ _ _ ih => exact ih
  | detour _ _ _ ih => exact ih

/-- A preferred trace closing at its nonflat initial side preserves
every flat rhombus. -/
theorem flat_preserving_of_initialSideReturn {h : Vertex n → ℝ} {φ : GridEdge n → ℝ}
    {first p q : DirectedTurn n}
    {w : (turnGraph n).Walk (.inl first.entrySide) (.inl p.exitSide)}
    {hFollow : p.Follows q} (hClose : q.exitSide = first.entrySide)
    (ht : PreferredTrace h φ first q (DirectedTurn.appendFollower w hFollow))
    (hc : (DirectedTurn.initialSideReturnCycle w hFollow hClose).IsCycle)
    (hNonflat : ¬ DirectedTurn.FlatSide h first.entrySide) :
    ∀ r : RhombusIndex n, rhombusSlack r h = 0 →
      0 ≤ intRhombusSlack r (cyclePotential (DirectedTurn.initialSideReturnCycle w hFollow hClose)) := by
  let s := DirectedTurn.appendFollower w hFollow
  let c := DirectedTurn.initialSideReturnCycle w hFollow hClose
  have hLinear (t : DirectedTurn n) (hOcc : t.OccursCyclically c hc.not_nil) : t.Occurs s := by
    rcases hOcc with hOcc | hSplice
    · simpa only [c, s, DirectedTurn.initialSideReturnCycle, DirectedTurn.Occurs, Walk.darts_copy] using hOcc
    · have hBad := congrArg (fun d : (turnGraph n).Dart ↦ d.snd) hSplice.1
      exact (Sum.inr_ne_inl hBad).elim
  have hDistinct : (s.darts.map (·.fst)).Nodup := by
    have hCycleDistinct : (c.darts.map (·.fst)).Nodup := by
      rw [Walk.map_fst_darts]
      exact hc.nodup_dropLast_support
    simpa only [c, s, DirectedTurn.initialSideReturnCycle, Walk.darts_copy] using hCycleDistinct
  apply flat_preserving_of_allowed_cycle hc
  · intro t hOcc
    exact (ht.recorded_of_occurs (hLinear t hOcc)).allowed
  · intro a b ha hb hFollows
    rcases DirectedTurn.occursAdjacent_or_terminal hDistinct (hLinear a ha) (hLinear b hb) hFollows
      with hLinearPair | hEnd
    · exact (ht.recordedPair_of_occursAdjacent hLinearPair).allowedPair
    · have haEnd : a.exitSide = first.entrySide := (Sum.inl.inj hEnd).symm.trans hClose
      exact fun _ _ hFlat ↦ hNonflat (haEnd ▸ hFlat)

end QtSelection.LR.Hive.Fulton
