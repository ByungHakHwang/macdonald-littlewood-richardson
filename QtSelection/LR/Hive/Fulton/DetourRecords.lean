import QtSelection.LR.Hive.Fulton.DetourTrace
import QtSelection.LR.Hive.Fulton.TurnNeighbors

/-!
# Reading the choices made along a preferred trace

Each complete turn retains its admissibility and the support on its
longitudinal side. Consecutive turns retain the rule that decided which
way to continue. These local facts apply to old occurrences when a
later return closes the trace.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation SimpleGraph

variable {n : ℕ}

namespace DirectedTurn

private abbrev dartPair (t : DirectedTurn n) : List (turnGraph n).Dart :=
  [t.entryDart, t.exitDart]

/-- The two complete turns appear consecutively in the linear walk. -/
def OccursAdjacent {a b : TurnVertex n} (p q : DirectedTurn n) (w : (turnGraph n).Walk a b) : Prop :=
  (p.dartPair ++ q.dartPair) <:+: w.darts

theorem OccursAdjacent.mono {a b c d : TurnVertex n} {p q : DirectedTurn n}
    {w : (turnGraph n).Walk a b} {v : (turnGraph n).Walk c d}
    (h : p.OccursAdjacent q w) (hw : w.IsSubwalk v) : p.OccursAdjacent q v :=
  h.trans hw.darts_isInfix

theorem occurs_appendFollower {a : TurnVertex n} {p q : DirectedTurn n}
    (w : (turnGraph n).Walk a (.inl p.exitSide)) (h : p.Follows q) :
    q.Occurs (appendFollower w h) := by
  rw [Occurs, darts_appendFollower]
  exact ⟨w.darts, [], by simp⟩

private theorem entryDart_ne_exitDart (p q : DirectedTurn n) : p.entryDart ≠ q.exitDart := by
  intro he
  have he' := congrArg (fun d : (turnGraph n).Dart ↦ d.fst) he
  exact Sum.inl_ne_inr he'

private theorem flatMap_dartPair_prefix_iff (x y : List (DirectedTurn n)) :
    x.flatMap dartPair <+: y.flatMap dartPair ↔ x <+: y := by
  induction x generalizing y with
  | nil => simp
  | cons p xs ih =>
    cases y with
    | nil => simp [List.flatMap_cons, dartPair]
    | cons q ys =>
      simp only [List.flatMap_cons, dartPair, List.cons_append, List.nil_append, List.cons_prefix_cons, ih]
      exact ⟨fun ⟨hEntry, hExit, hRest⟩ ↦ ⟨eq_of_darts_eq hEntry hExit, hRest⟩,
        fun ⟨he, hRest⟩ ↦ ⟨congrArg entryDart he, congrArg exitDart he, hRest⟩⟩

private theorem flatMap_dartPair_infix_iff (p : DirectedTurn n) (x y : List (DirectedTurn n)) :
    (p :: x).flatMap dartPair <:+: y.flatMap dartPair ↔ p :: x <:+: y := by
  refine ⟨?_, fun h ↦ h.flatMap dartPair⟩
  induction y with
  | nil => simp [List.flatMap_cons, dartPair]
  | cons q ys ih =>
    intro h
    change (p :: x).flatMap dartPair <:+: q.entryDart :: q.exitDart :: ys.flatMap dartPair at h
    rcases List.infix_cons_iff.mp h with hPrefix | hInfix
    · have hp : (p :: x).flatMap dartPair <+: (q :: ys).flatMap dartPair := hPrefix
      exact ((flatMap_dartPair_prefix_iff _ _).mp hp).isInfix
    · rcases List.infix_cons_iff.mp hInfix with hCross | hTail
      · exact (entryDart_ne_exitDart p q (List.cons_prefix_cons.mp hCross).1).elim
      · exact (ih hTail).trans ⟨[q], [], by simp⟩

/-- The choices attached to one occurrence of a turn. -/
structure Recorded (h : Vertex n → ℝ) (φ : GridEdge n → ℝ) (t : DirectedTurn n) : Prop where
  allowed : t.Allowed h
  clockwiseEnter : t.IsClockwise → 0 < triangleIncoming φ t.triangle t.entry
  counterclockwiseExit : t.IsCounterclockwise → triangleIncoming φ t.triangle t.exit < 0
  priority : t.IsCounterclockwise → ¬ FlatSide h t.entrySide →
    0 < triangleIncoming φ t.triangle t.entry → 0 ≤ triangleIncoming φ t.triangle t.entry.cw

/-- The choices attached to two successive occurrences. -/
structure RecordedPair (h : Vertex n → ℝ) (φ : GridEdge n → ℝ) (p q : DirectedTurn n) : Prop where
  follows : p.Follows q
  allowedPair : p.AllowedPair h q
  preference : ∀ t, p.DirectStep h φ t → p.HasPriority h t → p.HasPriority h q

theorem Initialized.recorded {h : Vertex n → ℝ} {φ : GridEdge n → ℝ} {t : DirectedTurn n}
    (ht : t.Initialized h φ) : t.Recorded h φ :=
  ⟨ht.allowed, fun _ ↦ ht.supported.1, fun _ ↦ ht.supported.2, fun hc _ _ ↦ ht.priority hc⟩

theorem DirectStep.recorded_of_preference {h : Vertex n → ℝ} {φ : GridEdge n → ℝ}
    {p q : DirectedTurn n} (ht : p.DirectStep h φ q)
    (hChoice : ∀ t, p.DirectStep h φ t → p.HasPriority h t → p.HasPriority h q) :
    q.Recorded h φ := by
  refine ⟨ht.2.1, fun _ ↦ ht.2.2.2.1, fun _ ↦ ht.2.2.2.2, ?_⟩
  intro hCCW hNonflat hEnter
  apply le_of_not_gt
  intro hOut
  let t := q.clockwiseChoice
  have hFollows : p.Follows t := ht.1
  have hNonflat' : ¬ FlatSide h p.exitSide := by rwa [ht.1.1]
  have hCW : t.IsClockwise := q.clockwiseChoice_isClockwise
  have hAlternative : p.DirectStep h φ t :=
    ⟨hFollows, fun hBad ↦ (not_isCounterclockwise_of_isClockwise hCW hBad).elim,
      fun _ _ ↦ hNonflat', ⟨hEnter, hOut⟩⟩
  rcases hChoice t hAlternative (.inr ⟨hNonflat', hCW⟩) with hFlat | ⟨_, hCW'⟩
  · exact hNonflat' hFlat.1
  · exact not_isClockwise_of_isCounterclockwise hCCW hCW'

theorem Swerve.first_recorded {h : Vertex n → ℝ} {φ : GridEdge n → ℝ}
    {p q s : DirectedTurn n} (ht : p.Swerve h φ q s) : q.Recorded h φ :=
  ⟨ht.firstAllowed, fun _ ↦ ht.enter,
    fun hc ↦ (not_isCounterclockwise_of_isClockwise ht.firstClockwise hc).elim,
    fun hc ↦ (not_isCounterclockwise_of_isClockwise ht.firstClockwise hc).elim⟩

theorem Swerve.second_recorded {h : Vertex n → ℝ} {φ : GridEdge n → ℝ}
    {p q s : DirectedTurn n} (ht : p.Swerve h φ q s) : s.Recorded h φ := by
  refine ⟨ht.secondAllowed,
    fun hc ↦ (not_isClockwise_of_isCounterclockwise ht.secondCounterclockwise hc).elim,
    fun _ ↦ ht.exit, ?_⟩
  intro _ hNonflat
  exact (hNonflat (ht.secondFollows.1 ▸ ht.middleFlat)).elim

end DirectedTurn

namespace PreferredTrace

open DirectedTurn

variable {h : Vertex n → ℝ} {φ : GridEdge n → ℝ} {first last : DirectedTurn n}
variable {w : (turnGraph n).Walk (.inl first.entrySide) (.inl last.exitSide)}

private theorem exists_turn_records (ht : PreferredTrace h φ first last w) :
    ∃ ts : List (DirectedTurn n), w.darts = ts.flatMap dartPair ∧
      ts.head? = some first ∧ ts.getLast? = some last ∧ first.Initialized h φ ∧
      (∀ t ∈ ts, t.Recorded h φ) ∧ ts.IsChain (RecordedPair h φ) := by
  induction ht with
  | initial hFirst =>
    exact ⟨[first], rfl, rfl, rfl, hFirst, by simpa using hFirst.recorded, List.IsChain.singleton _⟩
  | @single p q w hTrace hq priority ih =>
    obtain ⟨ts, hDarts, hHead, hLast, hFirst, hTurns, hChain⟩ := ih
    refine ⟨ts ++ [q], ?_, ?_, by simp, hFirst, ?_, ?_⟩
    · simp [hDarts]
    · simp [List.head?_append, hHead]
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hTurns t ht
      · have hEq : t = q := List.mem_singleton.mp ht
        rw [hEq]
        exact hq.recorded_of_preference priority
    · rw [List.isChain_append]
      refine ⟨hChain, List.IsChain.singleton _, ?_⟩
      intro a ha b hb
      have ha' : p = a := by simpa only [hLast, Option.mem_def, Option.some.injEq] using ha
      have hb' : q = b := by simpa using hb
      rw [← ha', ← hb']
      exact ⟨hq.1, hq.2.2.1, priority⟩
  | @detour p q s w hTrace hq noDirect ih =>
    obtain ⟨ts, hDarts, hHead, hLast, hFirst, hTurns, hChain⟩ := ih
    refine ⟨ts ++ [q, s], ?_, ?_, by simp, hFirst, ?_, ?_⟩
    · simp [hDarts]
    · simp [List.head?_append, hHead]
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hTurns t ht
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact hq.first_recorded
        · exact hq.second_recorded
    · rw [List.isChain_append]
      refine ⟨hChain, ?_, ?_⟩
      · simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true] using
          (show q.RecordedPair h φ s from ⟨hq.secondFollows, hq.secondPair,
            fun _ _ _ ↦ .inl ⟨hq.middleFlat, hq.secondCounterclockwise⟩⟩)
      · intro a ha b hb
        have ha' : p = a := by simpa only [hLast, Option.mem_def, Option.some.injEq] using ha
        have hb' : q = b := by simpa using hb
        rw [← ha', ← hb']
        exact ⟨hq.firstFollows, hq.firstPair, fun t ht _ ↦ (noDirect t ht).elim⟩

theorem last_occurs (ht : PreferredTrace h φ first last w) : last.Occurs w := by
  cases ht with
  | initial _ => simp [Occurs]
  | single _ hq _ => exact occurs_appendFollower _ hq.1
  | detour _ hs _ => exact occurs_appendFollower _ hs.secondFollows

/-- Every triangle visited by a trace carries one of its recorded turns. -/
theorem exists_occurs_at_triangle (ht : PreferredTrace h φ first last w)
    (t : UnitTriangle n) (hVisit : .inr t ∈ w.support) :
    ∃ q : DirectedTurn n, q.triangle = t ∧ q.Occurs w := by
  obtain ⟨ts, hDarts, _, _, _, _, _⟩ := ht.exists_turn_records
  rw [← Walk.map_fst_darts_append, List.mem_append, List.mem_singleton] at hVisit
  have hMem := hVisit.resolve_right Sum.inr_ne_inl
  obtain ⟨d, hd, hSrc⟩ := List.mem_map.mp hMem
  rw [hDarts, List.mem_flatMap] at hd
  obtain ⟨q, hq, hd⟩ := hd
  simp only [dartPair, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact (Sum.inl_ne_inr hSrc).elim
  · refine ⟨q, Sum.inr.inj hSrc, ?_⟩
    change ([q] : List (DirectedTurn n)).flatMap dartPair <:+: _
    rw [hDarts, flatMap_dartPair_infix_iff, List.singleton_infix_iff]
    exact hq

/-- Every complete turn in the trace has the recorded local properties. -/
theorem recorded_of_occurs (ht : PreferredTrace h φ first last w) {t : DirectedTurn n}
    (hOcc : t.Occurs w) : t.Recorded h φ := by
  obtain ⟨ts, hDarts, _, _, _, hRecord, _⟩ := ht.exists_turn_records
  change ([t] : List (DirectedTurn n)).flatMap dartPair <:+: _ at hOcc
  rw [hDarts, flatMap_dartPair_infix_iff, List.singleton_infix_iff] at hOcc
  exact hRecord t hOcc

/-- The preference certificate for adjacent complete turns. -/
theorem recordedPair_of_occursAdjacent (ht : PreferredTrace h φ first last w) {p q : DirectedTurn n}
    (hOcc : p.OccursAdjacent q w) : p.RecordedPair h φ q := by
  obtain ⟨ts, hDarts, _, _, _, _, hChain⟩ := ht.exists_turn_records
  change ([p, q] : List (DirectedTurn n)).flatMap dartPair <:+: _ at hOcc
  rw [hDarts, flatMap_dartPair_infix_iff] at hOcc
  exact (List.isChain_cons_cons.mp (hChain.infix hOcc)).1

/-- A turn entering from a flat side is preceded by a complete turn,
since the initial side is nonflat. -/
theorem preceding_of_occurs_of_flat (ht : PreferredTrace h φ first last w) {t : DirectedTurn n}
    (hOcc : t.Occurs w) (hFlat : FlatSide h t.entrySide) :
    ∃ p : DirectedTurn n, p.Occurs w ∧ p.OccursAdjacent t w := by
  obtain ⟨ts, hDarts, hHead, _, hFirst, _, _⟩ := ht.exists_turn_records
  change ([t] : List (DirectedTurn n)).flatMap dartPair <:+: _ at hOcc
  rw [hDarts, flatMap_dartPair_infix_iff, List.singleton_infix_iff, List.mem_iff_append] at hOcc
  obtain ⟨pre, post, he⟩ := hOcc
  revert he
  induction pre using List.reverseRecOn with
  | nil =>
    intro he
    have htFirst : t = first := by rw [he] at hHead; exact Option.some.inj hHead
    exact (hFirst.nonflat (htFirst ▸ hFlat)).elim
  | append_singleton pre p _ =>
    intro he
    have hInfix : [p, t] <:+: ts := ⟨pre, post, by simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using he.symm⟩
    refine ⟨p, ?_, ?_⟩
    · change ([p] : List (DirectedTurn n)).flatMap dartPair <:+: _
      rw [hDarts, flatMap_dartPair_infix_iff]
      exact (List.singleton_infix_iff _ _).mpr (hInfix.subset (by simp))
    · change ([p, t] : List (DirectedTurn n)).flatMap dartPair <:+: _
      rw [hDarts, flatMap_dartPair_infix_iff]
      exact hInfix

end PreferredTrace

end QtSelection.LR.Hive.Fulton
