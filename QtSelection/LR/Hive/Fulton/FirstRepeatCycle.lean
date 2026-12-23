import QtSelection.LR.Hive.Fulton.DetourTrace
import QtSelection.LR.Hive.Fulton.TurnNeighbors

/-!
# The first repeated vertex of a preferred trace

An internal side of a simple path already uses both of its incident
triangles. Consequently the earliest repeat is either the starting side
or a triangle reached through its previously unused third side.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation SimpleGraph

namespace DirectedTurn

variable {n : ℕ}

private theorem exists_triangle_of_adj_side {e : GridEdge n} {v : TurnVertex n}
    (h : (turnGraph n).Adj (.inl e) v) :
    ∃ t : UnitTriangle n, v = .inr t ∧ t ∈ e.incidentTriangles := by
  cases v with
  | inl v => exact h.elim
  | inr t => exact ⟨t, rfl, (mem_incidentTriangles_iff _ _).mpr ((turnGraph_adj_iff _ _).mp h)⟩

/-- At an internal side of a simple trace, every triangle incident to that
side already occurs on the trace. -/
theorem triangle_mem_of_internal_side {a b : TurnVertex n}
    {w : (turnGraph n).Walk a b} (hPath : w.IsPath) {e : GridEdge n}
    (hSide : Sum.inl e ∈ w.support) (hStart : Sum.inl e ≠ a) (hEnd : Sum.inl e ≠ b)
    {t : UnitTriangle n} (ht : t ∈ e.incidentTriangles) : Sum.inr t ∈ w.support := by
  obtain ⟨i, hi, hLe⟩ := Walk.mem_support_iff_exists_getVert.mp hSide
  have hPos : 0 < i := by
    by_contra! h
    have hi' : i = 0 := by omega
    rw [hi', Walk.getVert_zero] at hi
    exact hStart hi.symm
  have hLt : i < w.length := by
    by_contra! h
    have hi' : i = w.length := by omega
    rw [hi', Walk.getVert_length] at hi
    exact hEnd hi.symm
  have hPred := w.adj_getVert_succ (i := i - 1) (by omega)
  have hStep : i - 1 + 1 = i := by omega
  rw [hStep, hi] at hPred
  have hSucc := w.adj_getVert_succ hLt
  rw [hi] at hSucc
  obtain ⟨s, hs, hsMem⟩ := exists_triangle_of_adj_side hPred.symm
  obtain ⟨u, hu, huMem⟩ := exists_triangle_of_adj_side hSucc
  have hNe : s ≠ u := by
    intro he
    have hEq : w.getVert (i - 1) = w.getVert (i + 1) := hs.trans (he ▸ hu.symm)
    have hIdx := hPath.getVert_injOn (show i - 1 ≤ w.length by omega)
      (show i + 1 ≤ w.length by omega) hEq
    omega
  by_cases hEq : s = t
  · rw [← hEq, ← hs]
    exact w.getVert_mem_support _
  · rw [← other_triangle_unique hsMem huMem ht hNe hEq, ← hu]
    exact w.getVert_mem_support _

theorem support_appendFollower {a : TurnVertex n} {p q : DirectedTurn n}
    (w : (turnGraph n).Walk a (.inl p.exitSide)) (h : p.Follows q) :
    (appendFollower w h).support = w.support ++ [.inr q.triangle, .inl q.exitSide] := by
  rw [appendFollower, Walk.support_append, Walk.support_copy]
  rfl

/-- A single appended turn first repeats its triangle, or reaches the
starting side after its new triangle. -/
theorem repeat_appendFollower {first p q : DirectedTurn n}
    {w : (turnGraph n).Walk (.inl first.entrySide) (.inl p.exitSide)}
    (hPath : w.IsPath) (h : p.Follows q) (hRepeat : ¬ (appendFollower w h).IsPath) :
    Sum.inr q.triangle ∈ w.support ∨
      (Sum.inr q.triangle ∉ w.support ∧ q.exitSide = first.entrySide) := by
  by_cases ht : Sum.inr q.triangle ∈ w.support
  · exact Or.inl ht
  · apply Or.inr
    refine ⟨ht, ?_⟩
    have he : Sum.inl q.exitSide ∈ w.support := by
      by_contra he
      apply hRepeat
      rw [Walk.isPath_def, support_appendFollower, List.nodup_append]
      refine ⟨hPath.support_nodup, by simp, ?_⟩
      intro v hv u hmem hEq
      subst u
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ht hv
      · exact he hv
    by_contra hn
    have hEnd : Sum.inl q.exitSide ≠ (Sum.inl p.exitSide : TurnVertex n) := by
      intro he
      exact q.entrySide_ne_exitSide (h.1.symm.trans (Sum.inl.inj he).symm)
    exact ht (triangle_mem_of_internal_side hPath he
      (fun he ↦ hn (Sum.inl.inj he)) hEnd q.exit_incident)


private theorem follows_entry_adj {p q : DirectedTurn n} (h : p.Follows q) :
    (turnGraph n).Adj (.inl p.exitSide) (.inr q.triangle) := by
  rw [h.1]
  exact q.entryDart.adj

private theorem follows_entry_dart {p q : DirectedTurn n} (h : p.Follows q) :
    (⟨(.inl p.exitSide, .inr q.triangle), follows_entry_adj h⟩ : (turnGraph n).Dart) = q.entryDart := by
  apply Dart.ext
  exact Prod.ext (congrArg Sum.inl h.1) rfl

private theorem exit_adj (q : DirectedTurn n) :
    (turnGraph n).Adj (.inr q.triangle) (.inl q.exitSide) :=
  q.exitDart.adj

/-- The next trace prefix ends at the entering triangle, before its exit
has been traversed. -/
def appendEntry {a : TurnVertex n} {p q : DirectedTurn n}
    (w : (turnGraph n).Walk a (.inl p.exitSide)) (h : p.Follows q) :
    (turnGraph n).Walk a (.inr q.triangle) :=
  w.concat (follows_entry_adj h)

@[simp] theorem support_appendEntry {a : TurnVertex n} {p q : DirectedTurn n}
    (w : (turnGraph n).Walk a (.inl p.exitSide)) (h : p.Follows q) :
    (appendEntry w h).support = w.support ++ [.inr q.triangle] :=
  Walk.support_concat _ _

theorem appendFollower_eq_appendEntry_concat {a : TurnVertex n} {p q : DirectedTurn n}
    (w : (turnGraph n).Walk a (.inl p.exitSide)) (h : p.Follows q) :
    appendFollower w h = (appendEntry w h).concat (exit_adj q) := by
  apply Walk.ext_support
  rw [support_appendFollower, Walk.support_concat, support_appendEntry, List.append_assoc]
  rfl

theorem appendEntry_isPath_of_notMem {a : TurnVertex n} {p q : DirectedTurn n}
    {w : (turnGraph n).Walk a (.inl p.exitSide)} (h : p.Follows q) (hw : w.IsPath)
    (ht : Sum.inr q.triangle ∉ w.support) : (appendEntry w h).IsPath := by
  rw [Walk.isPath_def, support_appendEntry, List.nodup_append]
  exact ⟨hw.support_nodup, by simp, fun v hv u hu he ↦ ht (by simpa using (List.mem_singleton.mp hu) ▸ he ▸ hv)⟩

/-- The exact closed walk from the first occurrence of the returning
triangle to the newly added entering dart. -/
def triangleReturnCycle {a : TurnVertex n} {p q : DirectedTurn n}
    (w : (turnGraph n).Walk a (.inl p.exitSide)) (h : p.Follows q)
    (ht : Sum.inr q.triangle ∈ w.support) : (turnGraph n).Walk (.inr q.triangle) (.inr q.triangle) :=
  (w.dropUntil _ ht).concat (follows_entry_adj h)

theorem darts_triangleReturnCycle {a : TurnVertex n} {p q : DirectedTurn n}
    (w : (turnGraph n).Walk a (.inl p.exitSide)) (h : p.Follows q)
    (ht : Sum.inr q.triangle ∈ w.support) :
    (triangleReturnCycle w h ht).darts = (w.dropUntil _ ht).darts ++ [q.entryDart] := by
  rw [triangleReturnCycle, Walk.darts_concat, follows_entry_dart h, List.concat_eq_append]

theorem triangleReturnCycle_subwalk_entry {a : TurnVertex n} {p q : DirectedTurn n}
    (w : (turnGraph n).Walk a (.inl p.exitSide)) (h : p.Follows q)
    (ht : Sum.inr q.triangle ∈ w.support) :
    (triangleReturnCycle w h ht).IsSubwalk (appendEntry w h) := by
  refine ⟨w.takeUntil _ ht, .nil, ?_⟩
  rw [Walk.append_nil, triangleReturnCycle, appendEntry, Walk.append_concat, w.take_spec ht]

theorem triangleReturnCycle_subwalk {a : TurnVertex n} {p q : DirectedTurn n}
    (w : (turnGraph n).Walk a (.inl p.exitSide)) (h : p.Follows q)
    (ht : Sum.inr q.triangle ∈ w.support) :
    (triangleReturnCycle w h ht).IsSubwalk (appendFollower w h) := by
  rw [appendFollower_eq_appendEntry_concat]
  exact (triangleReturnCycle_subwalk_entry w h ht).concat (exit_adj q)

theorem triangleReturnCycle_isCycle {a : TurnVertex n} {p q : DirectedTurn n}
    {w : (turnGraph n).Walk a (.inl p.exitSide)} (h : p.Follows q)
    (ht : Sum.inr q.triangle ∈ w.support) (hPath : w.IsPath)
    (hNo : NoImmediateReversal (appendFollower w h)) :
    (triangleReturnCycle w h ht).IsCycle := by
  have hLen : 0 < (triangleReturnCycle w h ht).length := by
    rw [triangleReturnCycle, Walk.length_concat]
    omega
  apply Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
  refine ⟨?_, closed_length_ge_three (Walk.not_nil_iff_lt_length.mpr hLen)
    (hNo.subwalk (triangleReturnCycle_subwalk w h ht))⟩
  rw [triangleReturnCycle, Walk.dropLast_concat, Walk.isPath_copy]
  exact hPath.dropUntil ht

/-- The closed walk is the entire extended trace when its last side is the
starting side. -/
def initialSideReturnCycle {first p q : DirectedTurn n}
    (w : (turnGraph n).Walk (.inl first.entrySide) (.inl p.exitSide)) (h : p.Follows q)
    (he : q.exitSide = first.entrySide) :
    (turnGraph n).Walk (.inl first.entrySide) (.inl first.entrySide) :=
  (appendFollower w h).copy rfl (congrArg Sum.inl he)

theorem initialSideReturnCycle_isCycle {first p q : DirectedTurn n}
    {w : (turnGraph n).Walk (.inl first.entrySide) (.inl p.exitSide)} (h : p.Follows q)
    (he : q.exitSide = first.entrySide) (hPath : w.IsPath) (hFresh : .inr q.triangle ∉ w.support)
    (hNo : NoImmediateReversal (appendFollower w h)) :
    (initialSideReturnCycle w h he).IsCycle := by
  let c := initialSideReturnCycle w h he
  have hNil : ¬ c.Nil := Walk.not_nil_iff_lt_length.mpr (by simp [c, initialSideReturnCycle])
  have hCNo : NoImmediateReversal c := by simpa only [c, initialSideReturnCycle, NoImmediateReversal,
    Walk.darts_copy] using hNo
  apply Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
  refine ⟨?_, closed_length_ge_three hNil hCNo⟩
  rw [Walk.isPath_def, Walk.support_dropLast hNil]
  have hSupp : c.support = (appendEntry w h).support ++ [.inl first.entrySide] := by
    change (initialSideReturnCycle w h he).support = _
    rw [initialSideReturnCycle, Walk.support_copy, appendFollower_eq_appendEntry_concat,
      Walk.support_concat, he]
  rw [hSupp, List.dropLast_concat]
  exact (appendEntry_isPath_of_notMem h hPath hFresh).support_nodup



theorem Occurs.exitDart_mem {a b : TurnVertex n} {w : (turnGraph n).Walk a b} {t : DirectedTurn n}
    (ht : t.Occurs w) : t.exitDart ∈ w.darts :=
  ht.sublist.subset (by simp)

theorem Occurs.entryDart_mem {a b : TurnVertex n} {w : (turnGraph n).Walk a b} {t : DirectedTurn n}
    (ht : t.Occurs w) : t.entryDart ∈ w.darts :=
  ht.sublist.subset (by simp)

/-- Entering a triangle already visited in a simple trace uses its third
side, distinct from the two sides of its earlier turn. -/
theorem returning_entry_ne_old_sides {a : TurnVertex n} {p q old : DirectedTurn n}
    {w : (turnGraph n).Walk a (.inl p.exitSide)} (hPath : w.IsPath) (h : p.Follows q)
    (hLast : w.darts.getLast? = some p.exitDart) (hOld : old.Occurs w)
    (hTriangle : q.triangle = old.triangle) :
    q.entry ≠ old.entry ∧ q.entry ≠ old.exit := by
  have hFstNodup := hPath.support_nodup
  rw [← Walk.map_fst_darts_append] at hFstNodup
  have hSndNodup : (w.darts.map (fun d ↦ d.snd)).Nodup := by
    rw [Walk.map_snd_darts]
    exact hPath.support_nodup.tail
  constructor
  · intro he
    have hSide : old.entrySide = p.exitSide := by
      rw [h.1, entrySide, entrySide, hTriangle, he]
    have hmem : old.entryDart.fst ∈ w.darts.map (fun d ↦ d.fst) :=
      List.mem_map_of_mem hOld.entryDart_mem
    have hFst : old.entryDart.fst = .inl old.entrySide := rfl
    rw [hFst, hSide] at hmem
    exact (List.nodup_append.mp hFstNodup).2.2 _ hmem _ (by simp) rfl
  · intro he
    have hSide : old.exitSide = p.exitSide := by
      rw [h.1, exitSide, entrySide, hTriangle, he]
    have hEq : old.exitDart = p.exitDart :=
      List.inj_on_of_nodup_map hSndNodup hOld.exitDart_mem (List.mem_of_getLast? hLast)
        (congrArg Sum.inl hSide)
    have hT : old.triangle = p.triangle :=
      Sum.inr.inj (congrArg (fun d : (turnGraph n).Dart ↦ d.fst) hEq)
    exact h.2 (hT.symm.trans hTriangle.symm)

/-- At a triangle return the first dart is the old exit; the last dart
is the new entrance. -/
theorem triangleReturnCycle_darts_old_exit_new_entry {a : TurnVertex n} {p q old : DirectedTurn n}
    {w : (turnGraph n).Walk a (.inl p.exitSide)} (hPath : w.IsPath) (h : p.Follows q)
    (ht : Sum.inr q.triangle ∈ w.support) (hOld : old.Occurs w)
    (hTriangle : q.triangle = old.triangle) :
    ∃ middle, (triangleReturnCycle w h ht).darts = old.exitDart :: middle ++ [q.entryDart] := by
  let suffix := w.dropUntil (.inr q.triangle) ht
  have hNil : ¬ suffix.Nil := fun h ↦ Sum.inr_ne_inl h.eq
  have hFstNodup : (w.darts.map (fun d ↦ d.fst)).Nodup := by
    rw [Walk.map_fst_darts]
    exact (List.dropLast_sublist _).nodup hPath.support_nodup
  let d := suffix.firstDart hNil
  have hd : d ∈ w.darts := (w.darts_dropUntil_subset_darts ht) (suffix.firstDart_mem_darts hNil)
  have hFirst : d = old.exitDart :=
    List.inj_on_of_nodup_map hFstNodup hd hOld.exitDart_mem (congrArg Sum.inr hTriangle)
  have hHead : suffix.darts.head? = some old.exitDart := by
    have hDarts : suffix.darts ≠ [] := Walk.darts_eq_nil.not.mpr hNil
    rw [← hFirst]
    change suffix.darts.head? = some (suffix.firstDart hNil)
    rw [Walk.firstDart_eq_head_darts]
    exact List.head?_eq_some_head hDarts
  obtain ⟨middle, hm⟩ := List.head?_eq_some_iff.mp hHead
  refine ⟨middle, ?_⟩
  rw [darts_triangleReturnCycle, show (w.dropUntil (.inr q.triangle) ht).darts = _ from hm]

/-- The assigned cycle at the earliest repeated vertex of one new turn. -/
inductive AppendReturn {first p q : DirectedTurn n}
    (w : (turnGraph n).Walk (.inl first.entrySide) (.inl p.exitSide)) (h : p.Follows q) : Prop
  | triangle (hMem : Sum.inr q.triangle ∈ w.support)
      (cycle : (triangleReturnCycle w h hMem).IsCycle)
  | initialSide (hFresh : Sum.inr q.triangle ∉ w.support)
      (hClose : q.exitSide = first.entrySide)
      (cycle : (initialSideReturnCycle w h hClose).IsCycle)

theorem appendReturn_of_repeat {first p q : DirectedTurn n}
    {w : (turnGraph n).Walk (.inl first.entrySide) (.inl p.exitSide)}
    (hPath : w.IsPath) (h : p.Follows q) (hRepeat : ¬ (appendFollower w h).IsPath)
    (hNo : NoImmediateReversal (appendFollower w h)) : AppendReturn (first := first) w h := by
  rcases repeat_appendFollower hPath h hRepeat with hm | ⟨hf, hc⟩
  · exact .triangle hm (triangleReturnCycle_isCycle h hm hPath hNo)
  · exact .initialSide hf hc (initialSideReturnCycle_isCycle h hc hPath hf hNo)

end DirectedTurn

namespace PreferredTrace

variable {n : ℕ}

/-- Retains the actual block of the construction and the half of a swerve
where the earliest repeated vertex occurs. -/
inductive ClassifiedRepeat (h : Vertex n → ℝ) (φ : GridEdge n → ℝ) (first : DirectedTurn n) : Prop
  | single {p q : DirectedTurn n} {w : (turnGraph n).Walk (.inl first.entrySide) (.inl p.exitSide)}
      (hTrace : PreferredTrace h φ first p w) (hPath : w.IsPath) (hq : p.DirectStep h φ q)
      (priority : ∀ s, p.DirectStep h φ s → p.HasPriority h s → p.HasPriority h q)
      (returnCycle : DirectedTurn.AppendReturn (first := first) w hq.1)
  | firstDetour {p q s : DirectedTurn n} {w : (turnGraph n).Walk (.inl first.entrySide) (.inl p.exitSide)}
      (hTrace : PreferredTrace h φ first p w) (hPath : w.IsPath) (hs : p.Swerve h φ q s)
      (noDirect : ∀ t, ¬ p.DirectStep h φ t)
      (returnCycle : DirectedTurn.AppendReturn (first := first) w hs.firstFollows)
  | secondDetour {p q s : DirectedTurn n}
      {w : (turnGraph n).Walk (.inl first.entrySide) (.inl p.exitSide)}
      (hTrace : PreferredTrace h φ first p w) (hs : p.Swerve h φ q s)
      (noDirect : ∀ t, ¬ p.DirectStep h φ t)
      (hPath : (DirectedTurn.appendFollower w hs.firstFollows).IsPath)
      (returnCycle : DirectedTurn.AppendReturn (first := first)
        (DirectedTurn.appendFollower w hs.firstFollows) hs.secondFollows)

/-- The earliest return uses the selected turn, or the first half of the
selected swerve whose appended prefix repeats a vertex. -/
theorem FirstRepeat.classify {h : Vertex n → ℝ} {φ : GridEdge n → ℝ} {first : DirectedTurn n}
    (hr : FirstRepeat h φ first) : ClassifiedRepeat h φ first := by
  cases hr with
  | single ht hp hq hPrior hRepeat =>
      have hNo := (PreferredTrace.single ht hq hPrior).noImmediateReversal
      exact .single ht hp hq hPrior (DirectedTurn.appendReturn_of_repeat hp hq.1 hRepeat hNo)
  | @detour p q s w ht hp hs hNoDirect hRepeat =>
      have hNo := (PreferredTrace.detour ht hs hNoDirect).noImmediateReversal
      by_cases hMid : (DirectedTurn.appendFollower w hs.firstFollows).IsPath
      · exact .secondDetour ht hs hNoDirect hMid
          (DirectedTurn.appendReturn_of_repeat hMid hs.secondFollows hRepeat hNo)
      · have hNo' := hNo.subwalk (DirectedTurn.subwalk_appendFollower _ hs.secondFollows)
        exact .firstDetour ht hp hs hNoDirect (DirectedTurn.appendReturn_of_repeat hp hs.firstFollows hMid hNo')

end PreferredTrace

end QtSelection.LR.Hive.Fulton
