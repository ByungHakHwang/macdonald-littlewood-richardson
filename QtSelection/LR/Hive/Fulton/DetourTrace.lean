import QtSelection.LR.Hive.Fulton.DetourInitialization
import QtSelection.LR.Hive.Fulton.DetourPriority

/-!
# Traces of successive preferred continuations

An open trace has a supported exit, and its last clockwise turn also has
a supported entrance. The two choices of append preserve these facts
and retain the preceding turns needed by the local flatness obstruction.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation SimpleGraph

variable {n : ℕ}

namespace DirectedTurn

def appendFollower {a : TurnVertex n} {p q : DirectedTurn n}
    (w : (turnGraph n).Walk a (.inl p.exitSide)) (h : p.Follows q) :
    (turnGraph n).Walk a (.inl q.exitSide) :=
  w.append (q.walk.copy (congrArg Sum.inl h.1.symm) rfl)

@[simp] theorem darts_appendFollower {a : TurnVertex n} {p q : DirectedTurn n}
    (w : (turnGraph n).Walk a (.inl p.exitSide)) (h : p.Follows q) :
    (appendFollower w h).darts = w.darts ++ [q.entryDart, q.exitDart] := by
  simp [appendFollower]

@[simp] theorem length_appendFollower {a : TurnVertex n} {p q : DirectedTurn n}
    (w : (turnGraph n).Walk a (.inl p.exitSide)) (h : p.Follows q) :
    (appendFollower w h).length = w.length + 2 := by
  rw [appendFollower, Walk.length_append, Walk.length_copy]
  rfl

theorem walk_isPath (t : DirectedTurn n) : t.walk.IsPath := by
  apply Walk.IsPath.mk'
  change [Sum.inl t.entrySide, Sum.inr t.triangle, Sum.inl t.exitSide].Nodup
  simp [t.entrySide_ne_exitSide]

theorem subwalk_appendFollower {a : TurnVertex n} {p q : DirectedTurn n}
    (w : (turnGraph n).Walk a (.inl p.exitSide)) (h : p.Follows q) :
    w.IsSubwalk (appendFollower w h) :=
  Walk.isSubwalk_of_append_left rfl

/-- Initialization and its guard on the first continuation. -/
structure Initialized (h : Vertex n → ℝ) (φ : GridEdge n → ℝ) (p : DirectedTurn n) : Prop where
  allowed : p.Allowed h
  supported : p.Supported φ
  nonflat : ¬ FlatSide h p.entrySide
  guard : p.IsClockwise → ∀ q : DirectedTurn n, p.Follows q → FlatSide h p.exitSide →
    ¬ FlatSide h (triangleSide q.triangle q.entry.cw)
  priority : p.IsCounterclockwise → 0 ≤ triangleIncoming φ p.triangle p.entry.cw

theorem exists_initialized {h f : Vertex n → ℝ} (hh : RhombusConcave h)
    (hBorder : ∀ p, ¬ IsInterior p → f p = 0) (hNegative : ∃ p, f p < 0)
    (hFeasible : ∀ r, rhombusSlack r h = 0 → 0 ≤ rhombusSlack r f) :
    ∃ p : DirectedTurn n, Initialized h (fun e : GridEdge n ↦ e.signedLabel f) p := by
  obtain ⟨p, hAllow, hSup, hNonflat, hGuard, hPriority⟩ :=
    exists_initialized_turn_with_priority hh hBorder hNegative hFeasible
  exact ⟨p, hAllow, hSup, hNonflat, hGuard, hPriority⟩

end DirectedTurn

/-- A trace assembled in blocks of one supported turn or one swerve. -/
inductive PreferredTrace (h : Vertex n → ℝ) (φ : GridEdge n → ℝ) (first : DirectedTurn n) :
    (last : DirectedTurn n) → (turnGraph n).Walk (.inl first.entrySide) (.inl last.exitSide) → Prop
  | initial (hFirst : first.Initialized h φ) : PreferredTrace h φ first first first.walk
  | single {p q : DirectedTurn n} {w : (turnGraph n).Walk (.inl first.entrySide) (.inl p.exitSide)}
      (hTrace : PreferredTrace h φ first p w) (hq : p.DirectStep h φ q)
      (priority : ∀ s, p.DirectStep h φ s → p.HasPriority h s → p.HasPriority h q) :
      PreferredTrace h φ first q (DirectedTurn.appendFollower w hq.1)
  | detour {p q s : DirectedTurn n} {w : (turnGraph n).Walk (.inl first.entrySide) (.inl p.exitSide)}
      (hTrace : PreferredTrace h φ first p w) (hs : p.Swerve h φ q s)
      (noDirect : ∀ t, ¬ p.DirectStep h φ t) :
      PreferredTrace h φ first s
        (DirectedTurn.appendFollower (DirectedTurn.appendFollower w hs.firstFollows) hs.secondFollows)

namespace PreferredTrace

variable {h : Vertex n → ℝ} {φ : GridEdge n → ℝ} {first last : DirectedTurn n}
variable {w : (turnGraph n).Walk (.inl first.entrySide) (.inl last.exitSide)}

theorem allowed (ht : PreferredTrace h φ first last w) : last.Allowed h := by
  cases ht with
  | initial hFirst => exact hFirst.allowed
  | single _ hq _ => exact hq.2.1
  | detour _ hs _ => exact hs.secondAllowed

theorem exit_lt_zero (ht : PreferredTrace h φ first last w) :
    triangleIncoming φ last.triangle last.exit < 0 := by
  cases ht with
  | initial hFirst => exact hFirst.supported.2
  | single _ hq _ => exact hq.2.2.2.2
  | detour _ hs _ => exact hs.exit

theorem enter_pos_of_clockwise (ht : PreferredTrace h φ first last w)
    (hCW : last.IsClockwise) : 0 < triangleIncoming φ last.triangle last.entry := by
  cases ht with
  | initial hFirst => exact hFirst.supported.1
  | single _ hq _ => exact hq.2.2.2.1
  | detour _ hs _ => exact (DirectedTurn.not_isClockwise_of_isCounterclockwise hs.secondCounterclockwise hCW).elim

theorem hasPredecessorOrNonflatStart (ht : PreferredTrace h φ first last w) :
    last.HasPredecessorOrNonflatStart h := by
  cases ht with
  | initial hFirst => exact Or.inl hFirst.nonflat
  | single ht hq _ => exact Or.inr ⟨_, hq.1, ht.allowed, hq.2.2.1⟩
  | detour _ hs _ => exact Or.inr ⟨_, hs.secondFollows, hs.firstAllowed, hs.secondPair⟩

theorem predecessor_with_prefix_or_initial (ht : PreferredTrace h φ first last w) :
    last.Initialized h φ ∨ ∃ p : DirectedTurn n, p.Follows last ∧ p.Allowed h ∧
      p.AllowedPair h last ∧ p.HasPredecessorOrNonflatStart h := by
  cases ht with
  | initial hFirst => exact Or.inl hFirst
  | single ht hq _ =>
    exact Or.inr ⟨_, hq.1, ht.allowed, hq.2.2.1, ht.hasPredecessorOrNonflatStart⟩
  | detour ht hs _ => exact Or.inr ⟨_, hs.secondFollows, hs.firstAllowed, hs.secondPair,
      Or.inr ⟨_, hs.firstFollows, ht.allowed, hs.firstPair⟩⟩

theorem darts_getLast (ht : PreferredTrace h φ first last w) :
    w.darts.getLast? = some last.exitDart := by
  cases ht <;> simp

private theorem appendFollower_noImmediateReversal {p q : DirectedTurn n}
    {v : (turnGraph n).Walk (.inl first.entrySide) (.inl p.exitSide)}
    (hNo : NoImmediateReversal v) (hLast : v.darts.getLast? = some p.exitDart) (h : p.Follows q) :
    NoImmediateReversal (DirectedTurn.appendFollower v h) := by
  rw [NoImmediateReversal, DirectedTurn.darts_appendFollower, List.isChain_append]
  refine ⟨hNo, ?_, ?_⟩
  · simpa only [NoImmediateReversal, DirectedTurn.darts_walk] using q.walk_noImmediateReversal
  · intro d hd e he
    have hD : p.exitDart = d := by simpa only [hLast, Option.mem_def, Option.some.injEq] using hd
    have hE : q.entryDart = e := by simpa using he
    rw [← hD, ← hE]
    exact fun heq ↦ h.2 (Sum.inr.inj heq)

theorem noImmediateReversal (ht : PreferredTrace h φ first last w) :
    NoImmediateReversal w := by
  induction ht with
  | initial _ => exact first.walk_noImmediateReversal
  | single ht hq _ ih => exact appendFollower_noImmediateReversal ih ht.darts_getLast hq.1
  | detour ht hs _ ih =>
    apply appendFollower_noImmediateReversal
      (appendFollower_noImmediateReversal ih ht.darts_getLast hs.firstFollows) _ hs.secondFollows
    simp

/-- The first repeating extension, with the preceding simple path and its
precise choice of added turn or swerve. -/
inductive FirstRepeat (h : Vertex n → ℝ) (φ : GridEdge n → ℝ) (first : DirectedTurn n) : Prop
  | single {p q : DirectedTurn n} {w : (turnGraph n).Walk (.inl first.entrySide) (.inl p.exitSide)}
      (hTrace : PreferredTrace h φ first p w) (hPath : w.IsPath) (hq : p.DirectStep h φ q)
      (priority : ∀ s, p.DirectStep h φ s → p.HasPriority h s → p.HasPriority h q)
      (repeatVertex : ¬ (DirectedTurn.appendFollower w hq.1).IsPath)
  | detour {p q s : DirectedTurn n} {w : (turnGraph n).Walk (.inl first.entrySide) (.inl p.exitSide)}
      (hTrace : PreferredTrace h φ first p w) (hPath : w.IsPath) (hs : p.Swerve h φ q s)
      (noDirect : ∀ t, ¬ p.DirectStep h φ t)
      (repeatVertex :
        ¬ (DirectedTurn.appendFollower (DirectedTurn.appendFollower w hs.firstFollows) hs.secondFollows).IsPath)

/-- In a finite graph, strict length growth reaches a first repeated
vertex whenever every simple trace admits a preferred continuation. -/
theorem exists_first_repeat (hFirst : first.Initialized h φ)
    (hContinue : ∀ {p : DirectedTurn n}
      {v : (turnGraph n).Walk (.inl first.entrySide) (.inl p.exitSide)},
      PreferredTrace h φ first p v → v.IsPath → PreferredContinuation h φ p) :
    FirstRepeat h φ first := by
  classical
  have advance {p : DirectedTurn n}
      {v : (turnGraph n).Walk (.inl first.entrySide) (.inl p.exitSide)}
      (hp : v.IsPath) : v.length < Fintype.card (TurnVertex n) := by
    have hLen := hp.support_nodup.length_le_card
    rw [Walk.length_support] at hLen
    omega
  have terminate (k : ℕ) : ∀ {p : DirectedTurn n}
      {v : (turnGraph n).Walk (.inl first.entrySide) (.inl p.exitSide)},
      PreferredTrace h φ first p v → v.IsPath →
      Fintype.card (TurnVertex n) - v.length = k → FirstRepeat h φ first := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p v ht hp hk
      cases hContinue ht hp with
      | single q hq priority =>
        by_cases hPath : (DirectedTurn.appendFollower v hq.1).IsPath
        · have hBefore := advance hp
          have hSmall : Fintype.card (TurnVertex n) - (DirectedTurn.appendFollower v hq.1).length < k := by
            simp only [DirectedTurn.length_appendFollower]
            omega
          exact ih _ hSmall (.single ht hq priority) hPath rfl
        · exact .single ht hp hq priority hPath
      | detour q s hs noDirect =>
        let next := DirectedTurn.appendFollower (DirectedTurn.appendFollower v hs.firstFollows) hs.secondFollows
        by_cases hPath : next.IsPath
        · have hBefore := advance hp
          have hSmall : Fintype.card (TurnVertex n) - next.length < k := by
            dsimp only [next]
            simp only [DirectedTurn.length_appendFollower]
            omega
          exact ih _ hSmall (.detour ht hs noDirect) hPath rfl
        · exact .detour ht hp hs noDirect hPath
  exact terminate _ (.initial hFirst) first.walk_isPath rfl

end PreferredTrace

end QtSelection.LR.Hive.Fulton
