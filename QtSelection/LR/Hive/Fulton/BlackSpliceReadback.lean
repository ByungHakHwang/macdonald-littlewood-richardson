import QtSelection.LR.Hive.Fulton.FirstRepeatCycle
import QtSelection.LR.Hive.Fulton.SpliceLocal

/-!
# Reading the splice at a repeated triangle

Removing the prefix of the trace keeps all complete internal turns and
appends only the new entering dart. The cyclic turn at the splice uses
that dart and the old exit from the repeated triangle.
-/

namespace QtSelection.LR.Hive.Fulton.DirectedTurn

open Saturation SimpleGraph

variable {n : ℕ}

private theorem infix_of_append_singleton_of_getLast_ne {D : Type*} {part ds : List D} {d : D}
    (hLast : part.getLast? ≠ some d) (h : part <:+: ds ++ [d]) : part <:+: ds := by
  obtain ⟨pre, post, h⟩ := h
  cases post with
  | nil =>
    have hLast' := congrArg List.getLast? h
    rw [List.append_nil, List.getLast?_append, List.getLast?_append] at hLast'
    have hSome : part.getLast?.or pre.getLast? = some d := by simpa using hLast'
    cases hp : part.getLast? with
    | none => have he : part = [] := List.getLast?_eq_none_iff.mp hp
              simp [he]
    | some x =>
      rw [hp, Option.some_or] at hSome
      exact (hLast (hp.trans hSome)).elim
  | cons p post =>
    have he := congrArg List.dropLast h
    rw [List.dropLast_concat, List.dropLast_append_cons] at he
    exact ⟨pre, (p :: post).dropLast, he⟩

/-- A dart segment that cannot end at the newly appended entering dart
already occurs in the original open trace. -/
theorem infix_darts_of_triangleReturnCycle {a : TurnVertex n} {p q : DirectedTurn n}
    (w : (turnGraph n).Walk a (.inl p.exitSide)) (h : p.Follows q)
    (ht : Sum.inr q.triangle ∈ w.support) {ds : List (turnGraph n).Dart}
    (hLast : ds.getLast? ≠ some q.entryDart)
    (hDs : ds <:+: (triangleReturnCycle w h ht).darts) : ds <:+: w.darts := by
  rw [darts_triangleReturnCycle] at hDs
  exact (infix_of_append_singleton_of_getLast_ne hLast hDs).trans
    (w.darts_dropUntil_suffix_darts ht).isInfix

/-- Every complete internal turn of the closed trace was already a
complete turn of the original trace. -/
theorem occurs_of_triangleReturnCycle {a : TurnVertex n} {p q : DirectedTurn n}
    (w : (turnGraph n).Walk a (.inl p.exitSide)) (h : p.Follows q)
    (ht : Sum.inr q.triangle ∈ w.support) {t : DirectedTurn n}
    (hOcc : t.Occurs (triangleReturnCycle w h ht)) : t.Occurs w := by
  apply infix_darts_of_triangleReturnCycle w h ht _ hOcc
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, ne_eq, Option.some.injEq]
  intro he
  exact Sum.inr_ne_inl (congrArg (fun d : (turnGraph n).Dart ↦ d.fst) he)

/-- The unique cyclic turn at the joining point enters through the return
dart and leaves through the old exit. -/
theorem atSplice_triangleReturnCycle_iff {a : TurnVertex n} {p q old : DirectedTurn n}
    {w : (turnGraph n).Walk a (.inl p.exitSide)} (hPath : w.IsPath) (h : p.Follows q)
    (ht : Sum.inr q.triangle ∈ w.support) (hOld : old.Occurs w)
    (hTriangle : q.triangle = old.triangle) (hNe : q.entry ≠ old.exit)
    (hNonempty : ¬ (triangleReturnCycle w h ht).Nil) (t : DirectedTurn n) :
    t.AtSplice (triangleReturnCycle w h ht) hNonempty ↔ t = q.splice old hNe := by
  let c := triangleReturnCycle w h ht
  obtain ⟨mid, hDarts⟩ := triangleReturnCycle_darts_old_exit_new_entry hPath h ht hOld hTriangle
  have hn : c.darts ≠ [] := by rw [hDarts]; simp
  have hF : c.firstDart hNonempty = old.exitDart := by
    have he : c.darts.head? = some old.exitDart := by rw [hDarts]; rfl
    rw [Walk.firstDart_eq_head_darts, ← Option.some.injEq, ← List.head?_eq_some_head hn]
    exact he
  have hL : c.lastDart hNonempty = q.entryDart := by
    have he : c.darts.getLast? = some q.entryDart := by
      rw [hDarts]
      rw [List.getLast?_append]
      rfl
    rw [Walk.lastDart_eq_getLast_darts, ← Option.some.injEq, ← List.getLast?_eq_some_getLast hn]
    exact he
  have hE : (q.splice old hNe).entryDart = q.entryDart := rfl
  have hX : (q.splice old hNe).exitDart = old.exitDart := by
    apply Dart.ext
    change (Sum.inr q.triangle, Sum.inl (triangleSide q.triangle old.exit)) =
      (Sum.inr old.triangle, Sum.inl (triangleSide old.triangle old.exit))
    rw [hTriangle]
  change t.entryDart = c.lastDart hNonempty ∧ t.exitDart = c.firstDart hNonempty ↔ _
  rw [hL, hF, ← hE, ← hX]
  exact ⟨fun he ↦ eq_of_darts_eq he.1 he.2, fun he ↦ ⟨congrArg entryDart he, congrArg exitDart he⟩⟩

/-- A cyclic turn of the truncated trace is an old complete turn or the
single splice turn. -/
theorem occursCyclically_triangleReturnCycle {a : TurnVertex n} {p q old : DirectedTurn n}
    {w : (turnGraph n).Walk a (.inl p.exitSide)} (hPath : w.IsPath) (h : p.Follows q)
    (ht : Sum.inr q.triangle ∈ w.support) (hOld : old.Occurs w)
    (hTriangle : q.triangle = old.triangle) (hNe : q.entry ≠ old.exit)
    (hNonempty : ¬ (triangleReturnCycle w h ht).Nil) {t : DirectedTurn n}
    (hOcc : t.OccursCyclically (triangleReturnCycle w h ht) hNonempty) : t.Occurs w ∨ t = q.splice old hNe :=
  hOcc.imp (occurs_of_triangleReturnCycle w h ht)
    ((atSplice_triangleReturnCycle_iff hPath h ht hOld hTriangle hNe hNonempty t).mp)

end QtSelection.LR.Hive.Fulton.DirectedTurn
