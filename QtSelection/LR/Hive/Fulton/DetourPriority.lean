import QtSelection.LR.Hive.Fulton.DetourContinuation

/-!
# Choosing the next turn or detour

The next admissible supported single turn takes precedence over a detour.
When both single turns are available, the common edge determines their
order. These conditions retain the choice information used at the splice
of the first repeated vertex.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

namespace DirectedTurn

/-- A supported single turn that can be appended locally. -/
def DirectStep (h : Vertex n → ℝ) (φ : GridEdge n → ℝ) (p q : DirectedTurn n) : Prop :=
  p.Follows q ∧ q.Allowed h ∧ p.AllowedPair h q ∧ q.Supported φ

/-- A flat entering edge gives priority to a counterclockwise next turn.
A nonflat entering edge gives priority to a clockwise next turn. -/
def HasPriority (h : Vertex n → ℝ) (p q : DirectedTurn n) : Prop :=
  (FlatSide h p.exitSide ∧ q.IsCounterclockwise) ∨
    (¬ FlatSide h p.exitSide ∧ q.IsClockwise)

/-- The clockwise and counterclockwise turns are mutually exclusive. -/
theorem not_isCounterclockwise_of_isClockwise {t : DirectedTurn n} (ht : t.IsClockwise) :
    ¬ t.IsCounterclockwise := by
  intro h
  have he : t.entry.cw = t.entry.ccw := ht.symm.trans h
  exact (show ∀ k : EdgeOrientation, k.cw ≠ k.ccw by decide) _ he

theorem not_isClockwise_of_isCounterclockwise {t : DirectedTurn n} (ht : t.IsCounterclockwise) :
    ¬ t.IsClockwise := fun h ↦ not_isCounterclockwise_of_isClockwise h ht

/-- The middle edge of a detour is flat. The entering and leaving edges
are supported even when the middle throughput vanishes. -/
structure Swerve (h : Vertex n → ℝ) (φ : GridEdge n → ℝ) (p q s : DirectedTurn n) : Prop where
  firstFollows : p.Follows q
  secondFollows : q.Follows s
  firstAllowed : q.Allowed h
  secondAllowed : s.Allowed h
  firstPair : p.AllowedPair h q
  secondPair : q.AllowedPair h s
  firstClockwise : q.IsClockwise
  secondCounterclockwise : s.IsCounterclockwise
  middleFlat : FlatSide h q.exitSide
  enter : 0 < triangleIncoming φ q.triangle q.entry
  exit : triangleIncoming φ s.triangle s.exit < 0

end DirectedTurn

/-- A choice of next turns, together with its precedence certificate. -/
inductive PreferredContinuation (h : Vertex n → ℝ) (φ : GridEdge n → ℝ)
    (p : DirectedTurn n) : Prop where
  | single (q : DirectedTurn n) (hq : p.DirectStep h φ q)
      (priority : ∀ s, p.DirectStep h φ s → p.HasPriority h s → p.HasPriority h q)
  | detour (q s : DirectedTurn n) (hs : p.Swerve h φ q s)
      (noDirect : ∀ t, ¬ p.DirectStep h φ t)

/-- An admissible continuation can be chosen to obey the turn precedence. -/
theorem AllowedContinuation.preferred {h : Vertex n → ℝ} {φ : GridEdge n → ℝ} {p : DirectedTurn n}
    (hAny : AllowedContinuation h φ p) : PreferredContinuation h φ p := by
  classical
  by_cases hPreferred : ∃ q, p.DirectStep h φ q ∧ p.HasPriority h q
  · obtain ⟨q, hDirect, hP⟩ := hPreferred
    exact .single q hDirect (fun _ _ _ ↦ hP)
  · by_cases hDirect : ∃ q, p.DirectStep h φ q
    · obtain ⟨q, hq⟩ := hDirect
      exact .single q hq (fun s hs hp ↦ (hPreferred ⟨s, hs, hp⟩).elim)
    · cases hAny with
      | single q hFollow hTurn hPair hSupport =>
        exact (hDirect ⟨q, hFollow, hTurn, hPair, hSupport⟩).elim
      | detour q s hFollow hNext hTurn hLast hPair hMiddle hCW hCCW hFlat hEnter hExit =>
        exact .detour q s ⟨hFollow, hNext, hTurn, hLast, hPair, hMiddle, hCW, hCCW, hFlat, hEnter, hExit⟩
          (fun t ht ↦ hDirect ⟨t, ht⟩)

end QtSelection.LR.Hive.Fulton
