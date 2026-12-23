import QtSelection.LR.Hive.Fulton.DetourRecords

/-!
# Recovering consecutive turns from a simple walk

A side can be crossed at most once in a simple walk. Hence the two
complete turns through the same intermediate side occur consecutively.
In a closed walk the only exception is the initial side itself.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation SimpleGraph

variable {n : ℕ}

namespace DirectedTurn

private theorem occurs_indices {a b : TurnVertex n} {w : (turnGraph n).Walk a b} {p : DirectedTurn n}
    (h : p.Occurs w) :
    ∃ (i : ℕ) (hi : i < w.darts.length) (hi' : i + 1 < w.darts.length),
      w.darts[i] = p.entryDart ∧ w.darts[i + 1] = p.exitDart := by
  obtain ⟨i, hi, hAt⟩ := List.infix_iff_getElem?.mp h
  have hi' : i + 1 < w.darts.length := by simp only [List.length_cons, List.length_nil] at hi; omega
  have hi0 : i < w.darts.length := by omega
  refine ⟨i, hi0, hi', ?_, ?_⟩
  · have h0 := hAt 0 (by simp)
    simpa only [Nat.zero_add, getElem?_pos w.darts i hi0, List.getElem_cons_zero, Option.some.injEq] using h0
  · have h1 := hAt 1 (by simp)
    simpa only [show 1 + i = i + 1 by omega, getElem?_pos w.darts (i + 1) hi', List.getElem_cons_succ,
      List.getElem_cons_zero, Option.some.injEq] using h1

/-- Two turns using the same triangle in a simple open trace are equal. -/
theorem eq_of_occurs_same_triangle_of_path {a b : TurnVertex n} {w : (turnGraph n).Walk a b}
    (hPath : w.IsPath) {p q : DirectedTurn n} (hp : p.Occurs w) (hq : q.Occurs w)
    (hTriangle : p.triangle = q.triangle) : p = q := by
  obtain ⟨i, hi, hi', hPI, hPO⟩ := occurs_indices hp
  obtain ⟨j, hj, hj', hQI, hQO⟩ := occurs_indices hq
  have hDistinct : (w.darts.map (·.fst)).Nodup := by
    have hAll := hPath.support_nodup
    rw [← Walk.map_fst_darts_append, List.nodup_append] at hAll
    exact hAll.1
  have hIndex : i + 1 = j + 1 := by
    apply (hDistinct.getElem_inj_iff (hi := by simpa only [List.length_map] using hi') (hj := by simpa only [List.length_map] using hj')).mp
    rw [List.getElem_map, List.getElem_map, hPO, hQO]
    exact congrArg Sum.inr hTriangle
  have hEq : i = j := by omega
  subst j
  exact eq_of_darts_eq (hPI.symm.trans hQI) (hPO.symm.trans hQO)

/-- Two complete turns with a common intermediate side are adjacent in
a walk whose dart sources are distinct, unless the first turn already
ends at the terminal vertex. -/
theorem occursAdjacent_or_terminal {a b : TurnVertex n} {w : (turnGraph n).Walk a b}
    (hDistinct : (w.darts.map (·.fst)).Nodup)
    {p q : DirectedTurn n} (hp : p.Occurs w) (hq : q.Occurs w) (hFollow : p.Follows q) :
    p.OccursAdjacent q w ∨ b = .inl p.exitSide := by
  obtain ⟨i, hi, hi', hPI, hPO⟩ := occurs_indices hp
  obtain ⟨j, hj, hj', hQI, hQO⟩ := occurs_indices hq
  by_cases hThird : i + 2 < w.darts.length
  · have hAt := List.isChain_iff_getElem.mp w.isChain_dartAdj_darts (i + 1)
      (show i + 1 + 1 < w.darts.length from hThird)
    change w.darts[i + 1].snd = w.darts[i + 2].fst at hAt
    rw [hPO] at hAt
    have hIndex : i + 2 = j := by
      apply (hDistinct.getElem_inj_iff (hi := by simpa only [List.length_map] using hThird) (hj := by simpa only [List.length_map] using hj)).mp
      rw [List.getElem_map, List.getElem_map, ← hAt, hQI]
      exact congrArg Sum.inl hFollow.1
    have hFourth : i + 3 < w.darts.length := by omega
    have hIA : w.darts[i + 2] = q.entryDart := by
      subst j
      exact hQI
    have hOA : w.darts[i + 3] = q.exitDart := by
      subst j
      exact hQO
    left
    change [p.entryDart, p.exitDart, q.entryDart, q.exitDart] <:+: _
    apply List.infix_iff_getElem?.mpr
    refine ⟨i, by simp only [List.length_cons, List.length_nil]; omega, ?_⟩
    intro k hk
    have hk' : k < 4 := by simpa using hk
    interval_cases k
    · simpa [getElem?_pos w.darts i hi] using congrArg some hPI
    · simpa [Nat.add_comm 1 i, getElem?_pos w.darts (i + 1) hi'] using congrArg some hPO
    · simpa [Nat.add_comm 2 i, getElem?_pos w.darts (i + 2) hThird] using congrArg some hIA
    · simpa [Nat.add_comm 3 i, getElem?_pos w.darts (i + 3) hFourth] using congrArg some hOA
  · right
    have hPos : 0 < w.darts.length := by omega
    have hNotNil : ¬ w.Nil := by
      apply Walk.not_nil_iff_lt_length.mpr
      simpa using hPos
    have hIndex : w.darts.length - 1 = i + 1 := by omega
    have hExit : w.lastDart hNotNil = p.exitDart := by
      rw [Walk.lastDart_eq hNotNil hPos]
      simpa only [hIndex] using hPO
    exact congrArg (fun d : (turnGraph n).Dart ↦ d.snd) hExit

/-- No terminal exception arises in a simple open path. -/
theorem occursAdjacent_of_follows_of_path {a b : TurnVertex n} {w : (turnGraph n).Walk a b}
    (hPath : w.IsPath) {p q : DirectedTurn n} (hp : p.Occurs w) (hq : q.Occurs w)
    (hFollow : p.Follows q) : p.OccursAdjacent q w := by
  have hDarts : (w.darts.map (·.fst)).Nodup := by
    have hAll := hPath.support_nodup
    rw [← Walk.map_fst_darts_append, List.nodup_append] at hAll
    exact hAll.1
  rcases occursAdjacent_or_terminal hDarts hp hq hFollow with hAdj | hEnd
  · exact hAdj
  · have hqMem : q.entryDart ∈ w.darts :=
      hq.subset (by simp)
    have hb : b ∈ w.darts.map (·.fst) :=
      List.mem_map.mpr ⟨q.entryDart, hqMem, (congrArg Sum.inl hFollow.1).symm.trans hEnd.symm⟩
    have hAll := hPath.support_nodup
    rw [← Walk.map_fst_darts_append, List.nodup_append] at hAll
    exact (hAll.2.2 _ hb _ (by simp) rfl).elim

end DirectedTurn

end QtSelection.LR.Hive.Fulton
