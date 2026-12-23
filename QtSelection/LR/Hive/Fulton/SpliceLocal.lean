import QtSelection.LR.Hive.Fulton.DetourTrace

/-!
# Local splicing at a repeated triangle

The first return to a triangle joins the newly used incoming side to
the earlier outgoing side. At a counterclockwise single return, the
spliced turn is either unchanged or is clockwise with two nonflat
sides. At a clockwise single return, its exit is forced. The priority
rule excludes a new pair of clockwise turns across a flat exit.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

namespace DirectedTurn

/-- Enter through the returning side and leave through the old exit. -/
def splice (returnTurn old : DirectedTurn n) (hNe : returnTurn.entry ≠ old.exit) :
    DirectedTurn n :=
  ⟨returnTurn.triangle, returnTurn.entry, old.exit, hNe⟩

private theorem ccw_splice_directions : ∀ (a b c d : EdgeOrientation),
    a ≠ b → a ≠ c → b ≠ c → d = a.ccw →
    c = d ∨ (c = a.cw ∧ c = b.ccw ∧ a = b.cw) := by decide

private theorem cw_splice_directions : ∀ (a b c : EdgeOrientation),
    a ≠ b → a ≠ c → b ≠ c →
    (c = b.cw → b = a.cw) ∧ (c = b.ccw → c = a.cw) := by decide

/-- A supported clockwise return through the previously unused side has
the same exit as the original turn. Every clockwise turn in the trace
has a supported entrance, which rules out the opposite original turn. -/
theorem splice_eq_of_clockwise {φ : GridEdge n → ℝ} {returnTurn old : DirectedTurn n}
    (hTriangle : returnTurn.triangle = old.triangle) (hReturn : returnTurn.IsClockwise)
    (hSupport : returnTurn.Supported φ)
    (hOldEnter : old.IsClockwise → 0 < triangleIncoming φ old.triangle old.entry)
    (hNew : returnTurn.entry ≠ old.entry) (hNe : returnTurn.entry ≠ old.exit) :
    returnTurn.splice old hNe = returnTurn := by
  have hDirections := cw_splice_directions _ _ _ hNew hNe old.entry_ne_exit
  have hExit : old.exit = returnTurn.exit := by
    rcases old.isClockwise_or_isCounterclockwise with hCW | hCCW
    · have hh := hOldEnter hCW
      rw [hDirections.1 hCW, ← hReturn, ← hTriangle] at hh
      exact ((not_lt_of_ge hh.le) hSupport.2).elim
    · exact (hDirections.2 hCCW).trans hReturn.symm
  exact DirectedTurn.ext rfl rfl hExit

/-- A counterclockwise return preserves the local turn conditions at the
splice. If the exit changes, both sides of the new clockwise turn are
nonflat by the admissibility of the old and returning turns. -/
theorem splice_of_counterclockwise {h : Vertex n → ℝ} {φ : GridEdge n → ℝ}
    {returnTurn old : DirectedTurn n}
    (hTriangle : returnTurn.triangle = old.triangle) (hReturn : returnTurn.IsCounterclockwise)
    (hOld : old.Allowed h) (hAllowed : returnTurn.Allowed h) (hSupport : returnTurn.Supported φ)
    (hOldExit : old.IsCounterclockwise → triangleIncoming φ old.triangle old.exit < 0)
    (hNew : returnTurn.entry ≠ old.entry) (hNe : returnTurn.entry ≠ old.exit) :
    let spliced := returnTurn.splice old hNe
    spliced.Allowed h ∧ spliced.Supported φ ∧
      (∀ p : DirectedTurn n, p.Follows spliced → p.AllowedPair h spliced) ∧
      (∀ q : DirectedTurn n, spliced.AllowedPair h q) := by
  let spliced := returnTurn.splice old hNe
  rcases ccw_splice_directions _ _ _ _ hNew hNe old.entry_ne_exit hReturn with
    hSame | ⟨hCW, hOldCCW, hOldThird⟩
  · have he : spliced = returnTurn := DirectedTurn.ext rfl rfl hSame
    have hNoCW : ¬ spliced.IsClockwise := by rw [he]; exact not_isClockwise_of_isCounterclockwise hReturn
    have hSAllowed : spliced.Allowed h := by rw [he]; exact hAllowed
    have hSupport' : spliced.Supported φ := by rw [he]; exact hSupport
    exact ⟨hSAllowed, hSupport', fun _ _ _ hc ↦ (hNoCW hc).elim, fun _ hc ↦ (hNoCW hc).elim⟩
  · have hSplicedCW : spliced.IsClockwise := hCW
    have hNotCCW := not_isCounterclockwise_of_isClockwise hSplicedCW
    have hEnterNonflat : ¬ FlatSide h spliced.entrySide := by
      change ¬ FlatSide h (triangleSide returnTurn.triangle returnTurn.entry)
      rw [hTriangle, hOldThird]
      exact hOld hOldCCW
    have hExitNonflat : ¬ FlatSide h spliced.exitSide := by
      change ¬ FlatSide h (triangleSide returnTurn.triangle old.exit)
      rw [hCW]
      exact hAllowed hReturn
    have hExit : triangleIncoming φ spliced.triangle spliced.exit < 0 := by
      change triangleIncoming φ returnTurn.triangle old.exit < 0
      rw [hTriangle]
      exact hOldExit hOldCCW
    exact ⟨fun hc ↦ (hNotCCW hc).elim, ⟨hSupport.1, hExit⟩,
      fun _ hFollow _ _ ↦ hFollow.1.symm ▸ hEnterNonflat, fun _ _ _ ↦ hExitNonflat⟩

/-- If a clockwise splice would create a new clockwise pair across a
flat side, the old trace would have preferred the supported acute turn
there instead. The local guard ensures that acute turn is allowed. -/
theorem clockwise_splice_allowedPair {h f : Vertex n → ℝ} {returnTurn old next : DirectedTurn n}
    (hFeasible : ∀ r, rhombusSlack r h = 0 → 0 ≤ rhombusSlack r f)
    (hReturn : returnTurn.IsClockwise) (hOldFollow : old.Follows next)
    (hFollow : returnTurn.Follows next) (hIn : returnTurn.Supported (fun e ↦ e.signedLabel f))
    (hNextEnter : next.IsClockwise →
      0 < triangleIncoming (fun e : GridEdge n ↦ e.signedLabel f) next.triangle next.entry)
    (hGuard : FlatSide h returnTurn.exitSide → ¬ FlatSide h (triangleSide next.triangle next.entry.cw))
    (hChoice : ∀ t, old.DirectStep h (fun e ↦ e.signedLabel f) t →
      old.HasPriority h t → old.HasPriority h next) :
    returnTurn.AllowedPair h next := by
  intro _ hNextCW hFlat
  let t : DirectedTurn n := ⟨next.triangle, next.entry, next.entry.ccw, (EdgeOrientation.ccw_ne_self _).symm⟩
  have hTCCW : t.IsCounterclockwise := rfl
  have hNoCW := not_isClockwise_of_isCounterclockwise hTCCW
  have hOldFlat : FlatSide h old.exitSide := (hOldFollow.1.trans hFollow.1.symm) ▸ hFlat
  have hOut := counterclockwise_exit_supported_across_flat hFeasible hFollow hReturn hFlat hIn.1
  have hStep : old.DirectStep h (fun e ↦ e.signedLabel f) t :=
    ⟨hOldFollow, fun _ ↦ hGuard hFlat, fun _ hc ↦ (hNoCW hc).elim, ⟨hNextEnter hNextCW, hOut⟩⟩
  rcases hChoice t hStep (.inl ⟨hOldFlat, hTCCW⟩) with ⟨_, hc⟩ | ⟨hNonflat, _⟩
  · exact not_isCounterclockwise_of_isClockwise hNextCW hc
  · exact hNonflat hOldFlat

end DirectedTurn

end QtSelection.LR.Hive.Fulton
