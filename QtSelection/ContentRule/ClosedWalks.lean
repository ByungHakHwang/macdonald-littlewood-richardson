import QtSelection.ContentRule.Walks
import QtSelection.LR.Hive.Fulton.Detour
import QtSelection.LR.Hive.Fulton.EdgeAssignment
import QtSelection.LR.Hive.Measure.InteriorizedPathGeometry
import QtSelection.LR.Hive.Measure.InteriorizedRigidity
import QtSelection.LR.Hive.Measure.RigidVertexMissing

/-!
# Rigid measures have no closed walks

Let the Littlewood-Richardson coefficient of a triple be one. We prove that the support of
the measure of its hive contains no closed walk with admissible turns, and that one of the
six half-edges is missing at every lattice point.

We first enlarge the triangle, so that all lattice points of the support are interior. A walk
is moved to the unit triangles on one side of it. It then crosses the sides of the triangles.
An admissible turn becomes a sequence of turns through triangles such that no turn and no pair
of successive turns lowers the slack of a flat rhombus. If a closed walk through the triangles
crosses a side in both directions, then a part of it closes up to a shorter closed walk of the
same kind. Thus there is a closed walk that crosses some side in one direction only. Its signed
crossing numbers are the differences of a nonzero potential with zero boundary values. A small
multiple of this potential can be added to the hive. This contradicts the uniqueness of the
hive.
-/

noncomputable section

namespace QtSelection.ContentRule

open Finset QtSelection.LR QtSelection.LR.Hive QtSelection.LR.Hive.Measure
  QtSelection.LR.Hive.Fulton QtSelection.LR.Hive.Saturation

section Loops

variable {α : Type*} {R : α → α → Prop}

/-- A periodic sequence in which each term is related to the next one. -/
private structure IsLoop (R : α → α → Prop) (m : ℕ) (t : ℕ → α) : Prop where
  pos : 0 < m
  period : ∀ i, t (i + m) = t i
  step : ∀ i, R (t i) (t (i + 1))

private theorem exists_isLoop {g : ℕ → α} {k : ℕ} (hg : ∀ i < k, R (g i) (g (i + 1)))
    (hk : R (g k) (g 0)) : ∃ t, IsLoop R (k + 1) t := by
  refine ⟨fun i ↦ g (i % (k + 1)), k.succ_pos, fun i ↦ by simp, fun i ↦ ?_⟩
  have hi : i % (k + 1) < k + 1 := Nat.mod_lt _ k.succ_pos
  have hs : (i + 1) % (k + 1) = (i % (k + 1) + 1) % (k + 1) := (Nat.mod_add_mod ..).symm
  rcases (show i % (k + 1) < k ∨ i % (k + 1) = k by omega) with h | h
  · rw [hs, Nat.mod_eq_of_lt (by omega : i % (k + 1) + 1 < k + 1)]
    exact hg _ h
  · rwa [hs, h, Nat.mod_self]

private theorem exists_isLoop_of_transGen {x : α} (h : Relation.TransGen R x x) :
    ∃ m t, IsLoop R m t := by
  obtain ⟨y, hxy, hyx⟩ := Relation.TransGen.tail'_iff.mp h
  suffices H : ∃ (k : ℕ) (g : ℕ → α), g 0 = x ∧ g k = y ∧ ∀ i < k, R (g i) (g (i + 1)) by
    obtain ⟨k, g, h0, hk, hg⟩ := H
    exact ⟨_, exists_isLoop hg (by rwa [h0, hk])⟩
  clear hyx h
  induction hxy with
  | refl => exact ⟨0, fun _ ↦ x, rfl, rfl, by simp⟩
  | @tail y z _ hyz ih =>
    obtain ⟨k, g, h0, hk, hg⟩ := ih
    refine ⟨k + 1, fun i ↦ if i ≤ k then g i else z, by simpa, by simp, fun i hi ↦ ?_⟩
    rcases (show i < k ∨ i = k by omega) with h | rfl
    · simpa [h.le, Nat.succ_le_of_lt h] using hg i h
    · simpa [hk] using hyz

end Loops

variable {n : ℕ} {f : Vertex n → ℝ}

/-- The turn `u` can follow the turn `t` in an admissible walk through the triangles. -/
private def Next (f : Vertex n → ℝ) (t u : DirectedTurn n) : Prop :=
  t.Follows u ∧ t.Allowed f ∧ t.AllowedPair f u

section Cutting

private theorem triangle_unique {e : GridEdge n} {T U V : UnitTriangle n}
    (hT : e ∈ triangleSides T) (hU : e ∈ triangleSides U) (hV : e ∈ triangleSides V)
    (hTU : T ≠ U) (hTV : T ≠ V) : U = V := by
  rw [← mem_incidentTriangles_iff] at hT hU hV
  cases hr : e.dualRhombus with
  | none => simp [GridEdge.incidentTriangles, hr] at hT hU hV; rw [hU, hV]
  | some r =>
    rw [incidentTriangles_of_dualRhombus hr, mem_insert, mem_singleton] at hT hU hV
    grind

/-- A part of a walk that starts and ends in the triangle `T` at its side `d`. -/
private structure Segment (t : ℕ → DirectedTurn n) (a b : ℕ) (T : UnitTriangle n)
    (d : EdgeOrientation) : Prop where
  le : a ≤ b
  first : (t a).triangle = T
  last : (t b).triangle = T
  entry : (t a).entry = d
  exit : (t b).exit = d

variable {t : ℕ → DirectedTurn n} {a b m : ℕ} {T : UnitTriangle n} {d : EdgeOrientation}

private theorem Segment.add_two_le (h : Segment t a b T d) (ht : ∀ i, Next f (t i) (t (i + 1))) :
    a + 2 ≤ b := by
  obtain ⟨hle, h₁, h₂, h₃, h₄⟩ := h
  have h₅ : a ≠ b := by rintro rfl; exact (t a).entry_ne_exit (h₃.trans h₄.symm)
  have h₆ : a + 1 ≠ b := by rintro rfl; exact (ht a).1.2 (h₁.trans h₂.symm)
  omega

private theorem follows_entry {p q : DirectedTurn n} (h : p.Follows q) : q.entry = p.exit := by
  simpa [DirectedTurn.exitSide, DirectedTurn.entrySide] using
    (congrArg GridEdge.orientation h.1).symm

/-- A segment closes up to a shorter closed walk by a turn between its two other sides. -/
private theorem Segment.close (h : Segment t a b T d) (ht : ∀ i, Next f (t i) (t (i + 1)))
    (hne : (t a).exit ≠ (t b).entry)
    (hFlat : (t a).IsClockwise → ¬ DirectedTurn.FlatSide f (triangleSide T d)) :
    ∃ g, IsLoop (Next f) (b - a) g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (h.add_two_le ht)
  obtain ⟨-, h₁, h₂, h₃, h₄⟩ := h
  let N : DirectedTurn n := ⟨T, (t (a + 2 + k)).entry, (t a).exit, hne.symm⟩
  have hA : (t a).exit = d.cw ∧ (t (a + 2 + k)).entry = d.ccw ∨
      (t a).exit = d.ccw ∧ (t (a + 2 + k)).entry = d.cw := by
    have h₅ := EdgeOrientation.cases_ne (h₃ ▸ (t a).entry_ne_exit.symm)
    have h₆ := EdgeOrientation.cases_ne (h₄ ▸ (t (a + 2 + k)).entry_ne_exit)
    grind
  have hb := ht (a + k + 1)
  rw [show a + k + 1 + 1 = a + 2 + k by ring] at hb
  have hBefore : Next f (t (a + k + 1)) N := by
    refine ⟨⟨hb.1.1.trans ?_, hb.1.2.trans_eq h₂⟩, hb.2.1, fun _ hN ↦ ?_⟩
    · simp only [DirectedTurn.entrySide, h₂, N]
    · rcases hA with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · refine absurd hN ?_
        simp only [DirectedTurn.IsClockwise, N, hx, hy]
        cases d <;> decide
      · have hc := (ht a).2.1 (by simp [DirectedTurn.IsCounterclockwise, hx, h₃])
        rw [hb.1.1, DirectedTurn.entrySide, h₂, hy]
        rwa [h₁, h₃] at hc
  have hAfter : Next f N (t (a + 1)) := by
    refine ⟨⟨Eq.trans ?_ (ht a).1.1, h₁.symm.trans_ne (ht a).1.2⟩, fun hN ↦ ?_, fun hN _ ↦ ?_⟩
    · simp only [DirectedTurn.exitSide, h₁, N]
    · rcases hA with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hc := hFlat (by simp [DirectedTurn.IsClockwise, hx, h₃])
        simpa only [N, hy, EdgeOrientation.cw_ccw] using hc
      · refine absurd hN ?_
        simp only [DirectedTurn.IsCounterclockwise, N, hx, hy]
        cases d <;> decide
    · rcases hA with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · refine absurd hN ?_
        simp only [DirectedTurn.IsClockwise, N, hx, hy]
        cases d <;> decide
      · have hc := (ht (a + 2 + k)).2.1 (by
          simp [DirectedTurn.IsCounterclockwise, hy, h₄])
        simpa only [DirectedTurn.exitSide, N, hx, h₂, hy, EdgeOrientation.cw_cw] using hc
  rw [show a + 2 + k - a = k + 1 + 1 by omega]
  refine exists_isLoop (g := fun i ↦ if i ≤ k then t (a + 1 + i) else N) (fun i hi ↦ ?_) ?_
  · rcases (show i < k ∨ i = k by omega) with h | rfl
    · simpa [h.le, Nat.succ_le_of_lt h, add_assoc] using ht (a + 1 + i)
    · simpa [show a + 1 + i = a + i + 1 by ring] using hBefore
  · simpa using hAfter

/-- A closed walk that contains a segment is not a shortest one. -/
private theorem IsLoop.exists_shorter (ht : IsLoop (Next f) m t) (h : Segment t a b T d)
    (hm : b - a < m) : ∃ m' g, m' < m ∧ IsLoop (Next f) m' g := by
  induction hk : b - a using Nat.strong_induction_on generalizing a b T d with
  | _ k ih =>
  have hTwo := h.add_two_le ht.step
  have hb := ht.step (b - 1)
  rw [show b - 1 + 1 = b by omega] at hb
  obtain ⟨-, h₁, h₂, h₃, h₄⟩ := id h
  by_cases hEq : (t a).exit = (t b).entry
  · have hSide := triangleSide_mem_triangleSides (n := n)
    refine ih (b - 1 - (a + 1)) (by omega) (a := a + 1) (b := b - 1)
      (T := (t (a + 1)).triangle) (d := (t a).exit) ⟨by omega, rfl, ?_, ?_, ?_⟩ (by omega) rfl
    · refine triangle_unique (e := (t a).exitSide) (T := T) (h₁ ▸ hSide _ _) ?_ ?_ ?_ ?_
      · rw [show (t a).exitSide = (t (b - 1)).exitSide by
          rw [hb.1.1, DirectedTurn.exitSide, DirectedTurn.entrySide, h₁, h₂, hEq]]
        exact hSide _ _
      · exact (ht.step a).1.1 ▸ hSide _ _
      · exact h₂ ▸ hb.1.2.symm
      · exact h₁ ▸ (ht.step a).1.2
    · exact follows_entry (ht.step a).1
    · exact (follows_entry hb.1).symm.trans hEq.symm
  by_cases hFlat : (t a).IsClockwise → ¬ DirectedTurn.FlatSide f (triangleSide T d)
  · obtain ⟨g, hg⟩ := h.close ht.step hEq hFlat
    exact ⟨_, g, hm, hg⟩
  · push Not at hFlat
    obtain ⟨hcw, hFlat⟩ := hFlat
    have hx : (t a).exit = d.cw := h₃ ▸ hcw
    have hy : (t b).entry = d.ccw := by
      have := EdgeOrientation.cases_ne (h₄ ▸ (t b).entry_ne_exit)
      grind
    have hP := ht.step (a + m - 1)
    rw [show a + m - 1 + 1 = a + m by omega, ht.period] at hP
    have hQ := ht.step b
    have hP' : (t (a + m - 1)).exit = d := (follows_entry hP.1).symm.trans h₃
    have hQ' : (t (b + 1)).entry = d := (follows_entry hQ.1).trans h₄
    have hPc : (t (a + m - 1)).entry = d.cw := by
      refine (EdgeOrientation.cases_ne (hP' ▸ (t (a + m - 1)).entry_ne_exit)).resolve_right
        fun he ↦ hP.2.2 ?_ hcw ?_
      · simp [DirectedTurn.IsClockwise, he, hP']
      · rwa [hP.1.1, DirectedTurn.entrySide, h₁, h₃]
    have hQc : (t (b + 1)).exit = d.ccw := by
      refine (EdgeOrientation.cases_ne (hQ' ▸ (t (b + 1)).entry_ne_exit.symm)).resolve_left
        fun he ↦ hQ.2.2 ?_ ?_ ?_
      · simp [DirectedTurn.IsClockwise, h₄, hy]
      · simp [DirectedTurn.IsClockwise, he, hQ']
      · rwa [DirectedTurn.exitSide, h₂, h₄]
    have hLen : b + 1 ≠ a + m := by
      intro he
      rw [he, ht.period] at hQ
      exact hQ.1.2 (h₂.trans h₁.symm)
    have hSeg : Segment t (b + 1) (a + m - 1) (t (b + 1)).triangle d := by
      refine ⟨by omega, rfl, ?_, hQ', hP'⟩
      have hSide := triangleSide_mem_triangleSides (n := n)
      refine triangle_unique (e := triangleSide T d) (T := T) (hSide _ _) ?_ ?_
        (h₁ ▸ hP.1.2.symm) (h₂ ▸ hQ.1.2)
      · rw [show triangleSide T d = (t (a + m - 1)).exitSide by
          rw [hP.1.1, DirectedTurn.entrySide, h₁, h₃]]
        exact hSide _ _
      · rw [show triangleSide T d = (t (b + 1)).entrySide by
          rw [← hQ.1.1, DirectedTurn.exitSide, h₂, h₄]]
        exact hSide _ _
    obtain ⟨g, hg⟩ := hSeg.close ht.step (by rw [hPc, hQc]; cases d <;> decide) fun hc ↦ by
      rw [DirectedTurn.IsClockwise, hQc, hQ'] at hc
      cases d <;> simp [EdgeOrientation.cw, EdgeOrientation.ccw] at hc
    exact ⟨_, g, by omega, hg⟩

/-- If there is a closed walk, then there is one that crosses some side in one direction only. -/
private theorem IsLoop.exists_oneWay (ht : IsLoop (Next f) m t) :
    ∃ m g, IsLoop (Next f) m g ∧
      ∀ i < m, ¬ ((g i).triangle = (g 0).triangle ∧ (g i).entry = (g 0).exit) := by
  induction m using Nat.strong_induction_on generalizing t with
  | _ m ih =>
  by_cases h : ∀ i < m, ¬ ((t i).triangle = (t 0).triangle ∧ (t i).entry = (t 0).exit)
  · exact ⟨m, t, ht, h⟩
  push Not at h
  obtain ⟨i, hi, h₁, h₂⟩ := h
  have h₀ : t m = t 0 := by simpa using ht.period 0
  have hi₀ : i ≠ 0 := by rintro rfl; exact (t 0).entry_ne_exit h₂
  obtain ⟨m', g, hm', hg⟩ := ht.exists_shorter (a := i) (b := m)
    ⟨hi.le, h₁, by rw [h₀], h₂, by rw [h₀]⟩ (by omega)
  exact ih m' hm' hg

end Cutting

section Potential

variable {t : ℕ → DirectedTurn n} {m : ℕ}

private def enters (t : DirectedTurn n) (T : UnitTriangle n) (d : EdgeOrientation) : ℤ :=
  if t.triangle = T ∧ t.entry = d then 1 else 0

private def leaves (t : DirectedTurn n) (T : UnitTriangle n) (d : EdgeOrientation) : ℤ :=
  if t.triangle = T ∧ t.exit = d then 1 else 0

/-- The number of times that a closed walk enters the triangle `T` through its side `d`, minus
the number of times that it leaves the triangle there. -/
private def crossing (m : ℕ) (t : ℕ → DirectedTurn n) (T : UnitTriangle n)
    (d : EdgeOrientation) : ℤ :=
  ∑ i ∈ range m, (enters (t (i + 1)) T d - leaves (t i) T d)

private theorem IsLoop.sum_shift {α : Type*} {R : α → α → Prop} {t : ℕ → α}
    (ht : IsLoop R m t) (F : α → ℤ) :
    ∑ i ∈ range m, F (t (i + 1)) = ∑ i ∈ range m, F (t i) := by
  have h := ht.period 0
  rw [zero_add] at h
  have := (sum_range_succ (fun i ↦ F (t i)) m).symm.trans (sum_range_succ' (fun i ↦ F (t i)) m)
  simp only [h] at this
  linarith

private theorem IsLoop.crossing_eq (ht : IsLoop (Next f) m t) (T : UnitTriangle n)
    (d : EdgeOrientation) :
    crossing m t T d = ∑ i ∈ range m, (enters (t i) T d - leaves (t i) T d) := by
  rw [crossing, sum_sub_distrib, sum_sub_distrib, ht.sum_shift fun u ↦ enters u T d]

private theorem IsLoop.sum_crossing (ht : IsLoop (Next f) m t) (T : UnitTriangle n) :
    ∑ d, crossing m t T d = 0 := by
  simp_rw [ht.crossing_eq]
  rw [sum_comm]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases h : (t i).triangle = T <;> simp [enters, leaves, h]

private theorem rhombusTriangles_ne (r : RhombusIndex n) :
    (rhombusTriangles r).1 ≠ (rhombusTriangles r).2 := by
  obtain ⟨u, hu⟩ := rhombusTriangles_has_up r
  obtain ⟨v, hv⟩ := rhombusTriangles_has_down r
  simp [hu, hv]

/-- The two triangles at an interior side see opposite crossings. -/
private theorem IsLoop.crossing_down (ht : IsLoop (Next f) m t) (r : RhombusIndex n) :
    let d := (GridEdge.ofRhombus r).orientation
    crossing m t (rhombusTriangles r).2 d = -crossing m t (rhombusTriangles r).1 d := by
  intro d
  rw [crossing, crossing, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hU, hD⟩ := shortEdge_mem_triangleSides r
  have hNe := rhombusTriangles_ne r
  have hF := (ht.step i).1
  have hEntry := follows_entry hF
  have key {U V : UnitTriangle n} (hU : GridEdge.ofRhombus r ∈ triangleSides U)
      (hV : GridEdge.ofRhombus r ∈ triangleSides V) (hUV : U ≠ V) :
      (t i).triangle = U ∧ (t i).exit = d ↔
        (t (i + 1)).triangle = V ∧ (t (i + 1)).entry = d := by
    rw [hEntry]
    refine and_congr_left fun hd ↦ ?_
    have h₁ : (t i).exitSide ∈ triangleSides (t i).triangle := triangleSide_mem_triangleSides _ _
    have h₂ : (t i).exitSide ∈ triangleSides (t (i + 1)).triangle := by
      rw [hF.1]; exact triangleSide_mem_triangleSides _ _
    constructor <;> intro h
    · have he : (t i).exitSide = GridEdge.ofRhombus r := by
        rw [DirectedTurn.exitSide, h, hd]
        exact triangleSide_eq_of_mem_triangleSides hU
      exact triangle_unique (T := U) hU (he ▸ h₂) hV (h ▸ hF.2) hUV
    · have he : (t i).exitSide = GridEdge.ofRhombus r := by
        rw [hF.1, DirectedTurn.entrySide, h, hEntry, hd]
        exact triangleSide_eq_of_mem_triangleSides hV
      exact triangle_unique (T := V) hV (he ▸ h₁) hU (h ▸ hF.2.symm) hUV.symm
  simp only [enters, leaves, key hU hD hNe, key hD hU hNe.symm]
  ring

/-- The signed number of crossings of an edge. -/
private def edgeCrossing (m : ℕ) (t : ℕ → DirectedTurn n) (e : GridEdge n) : ℤ :=
  crossing m t (.inl e.upTriangle) e.orientation

private theorem IsLoop.triangleIncoming_eq (ht : IsLoop (Next f) m t) (T : UnitTriangle n)
    (d : EdgeOrientation) :
    triangleIncoming (fun e ↦ (edgeCrossing m t e : ℝ)) T d = crossing m t T d := by
  have hSide := triangleSide_mem_triangleSides T d
  rcases T with p | p
  · rw [triangleIncoming, edgeCrossing, triangleSide_orientation,
      (mem_triangleSides_up_iff _ _).mp hSide]
  · obtain ⟨r, hr, hp⟩ := (mem_triangleSides_down_iff _ _).mp hSide
    have he := GridEdge.ofRhombus_of_dualRhombus hr
    have hd : (GridEdge.ofRhombus r).orientation = d := by rw [he, triangleSide_orientation]
    have hc := ht.crossing_down r
    dsimp only at hc
    rw [hp, hd, ← GridEdge.upTriangle_ofRhombus, he] at hc
    rw [triangleIncoming, edgeCrossing, triangleSide_orientation, hc, Int.cast_neg]

private theorem IsLoop.edgeCrossing_sum (ht : IsLoop (Next f) m t) (T : UnitTriangle n) :
    ∑ d, edgeCrossing m t (triangleSide T d) = 0 := by
  have h (d : EdgeOrientation) := ht.triangleIncoming_eq T d
  have hs := ht.sum_crossing T
  rcases T with p | p <;> simp only [triangleIncoming] at h
  · rw [← hs]
    exact sum_congr rfl fun d _ ↦ by exact_mod_cast h d
  · rw [← neg_eq_zero, ← sum_neg_distrib, ← hs]
    exact sum_congr rfl fun d _ ↦ by exact_mod_cast h d

private theorem IsLoop.edgeCrossing_boundary (ht : IsLoop (Next f) m t) {e : GridEdge n}
    (he : e.dualRhombus = none) : edgeCrossing m t e = 0 := by
  have hUp : triangleSide (.inl e.upTriangle) e.orientation = e :=
    triangleSide_eq_of_mem_triangleSides ((mem_triangleSides_up_iff _ _).mpr rfl)
  rw [edgeCrossing, crossing]
  refine sum_eq_zero fun i _ ↦ ?_
  have hF := (ht.step i).1
  have key : (t i).exitSide ≠ e := by
    intro h
    have h₁ : (t i).triangle ∈ e.incidentTriangles := by
      rw [mem_incidentTriangles_iff, ← h]; exact triangleSide_mem_triangleSides _ _
    have h₂ : (t (i + 1)).triangle ∈ e.incidentTriangles := by
      rw [mem_incidentTriangles_iff, ← h, hF.1]; exact triangleSide_mem_triangleSides _ _
    simp only [GridEdge.incidentTriangles, he, Option.map_none, Option.toFinset_none,
      insert_empty_eq, mem_singleton] at h₁ h₂
    exact hF.2 (h₁.trans h₂.symm)
  rw [enters, leaves, ite_eq_right, ite_eq_right, sub_zero]
  · rintro ⟨h₁, h₂⟩
    exact key (by rw [DirectedTurn.exitSide, h₁, h₂, hUp])
  · rintro ⟨h₁, h₂⟩
    exact key (by rw [hF.1, DirectedTurn.entrySide, h₁, h₂, hUp])

/-- At a flat rhombus, each entrance at an acute corner is followed by an exit at the other. -/
private theorem IsLoop.crossing_acute (ht : IsLoop (Next f) m t) {r : RhombusIndex n}
    (hr : rhombusSlack r f = 0) :
    let a := (GridEdge.ofRhombus r).orientation.ccw
    crossing m t (rhombusTriangles r).1 a + crossing m t (rhombusTriangles r).2 a ≤ 0 := by
  intro a
  obtain ⟨hU, hD⟩ := shortEdge_mem_triangleSides r
  have key {U V : UnitTriangle n} (hU : GridEdge.ofRhombus r ∈ triangleSides U)
      (hV : GridEdge.ofRhombus r ∈ triangleSides V) (hUV : U ≠ V) (i : ℕ) :
      enters (t i) U a ≤ leaves (t (i + 1)) V a := by
    unfold enters leaves
    split_ifs with h₁ h₂ <;> try norm_num
    refine h₂ ?_
    obtain ⟨hT, ha⟩ := h₁
    obtain ⟨hF, hAll, hPair⟩ := ht.step i
    have hU' := triangleSide_eq_of_mem_triangleSides hU
    have hFlat : DirectedTurn.FlatSide f (GridEdge.ofRhombus r) :=
      ⟨r, GridEdge.dualRhombus_ofRhombus r, hr⟩
    have hcw : (t i).IsClockwise := (t i).isClockwise_or_isCounterclockwise.resolve_right
      fun hc ↦ hAll hc (by rwa [hT, ha, EdgeOrientation.cw_ccw, hU'])
    have hx : (t i).exit = (GridEdge.ofRhombus r).orientation := by
      rw [show (t i).exit = (t i).entry.cw from hcw, ha, EdgeOrientation.cw_ccw]
    have he : (t i).exitSide = GridEdge.ofRhombus r := by
      rw [DirectedTurn.exitSide, hT, hx, hU']
    have hccw := (t (i + 1)).isClockwise_or_isCounterclockwise.resolve_left
      fun hc ↦ hPair hcw hc (he ▸ hFlat)
    refine ⟨triangle_unique (T := U) hU ?_ hV (hT ▸ hF.2) hUV, ?_⟩
    · rw [← he, hF.1]; exact triangleSide_mem_triangleSides _ _
    · rw [show (t (i + 1)).exit = (t (i + 1)).entry.ccw from hccw, follows_entry hF, hx]
  have hNe := rhombusTriangles_ne r
  have h₁ := sum_le_sum fun i (_ : i ∈ range m) ↦ key hU hD hNe i
  have h₂ := sum_le_sum fun i (_ : i ∈ range m) ↦ key hD hU hNe.symm i
  rw [ht.sum_shift fun u ↦ leaves u _ _] at h₁ h₂
  rw [ht.crossing_eq, ht.crossing_eq, sum_sub_distrib, sum_sub_distrib]
  linarith

/-- The crossing numbers of a closed walk are the differences of a potential that deforms the
hive. Therefore a rigid hive has no closed walk through the triangles. -/
private theorem IsLoop.false_of_subsingleton_fibre {h : Hive n ℝ}
    (hu : Subsingleton (Fibre (boundary h))) (ht : IsLoop (Next h.val) m t) : False := by
  obtain ⟨m, t, ht, hOne⟩ := ht.exists_oneWay
  let E := GridEdge.intCoordinateIncrements (edgeCrossing m t)
  have hE : E.Closed n := GridEdge.intCoordinateIncrements_closed _ ht.edgeCrossing_sum
  have hB : E.intCast.BoundaryZero n :=
    GridEdge.intCoordinateIncrements_boundaryZero _ fun _ ↦ ht.edgeCrossing_boundary
  have hNonzero : E.intCast.HasNonzeroEdge n := by
    refine GridEdge.intCoordinateIncrements_hasNonzeroEdge _ (t 0).exitSide fun h0 ↦ ?_
    have hc : (crossing m t (t 0).triangle (t 0).exit : ℝ) = 0 := by
      have := ht.triangleIncoming_eq (t 0).triangle (t 0).exit
      rw [DirectedTurn.exitSide] at h0
      generalize (t 0).triangle = T at *
      rcases T with p | p <;> simpa [triangleIncoming, h0, eq_comm] using this
    have hlt : crossing m t (t 0).triangle (t 0).exit < 0 := by
      rw [ht.crossing_eq]
      refine sum_neg' (fun i hi ↦ ?_) ⟨0, mem_range.mpr ht.pos, ?_⟩
      · rw [enters, ite_eq_right (hOne i (mem_range.mp hi)), leaves]
        split_ifs <;> norm_num
      · rw [enters, ite_eq_right (hOne 0 ht.pos), leaves, ite_eq_left ⟨rfl, rfl⟩]
        norm_num
    exact hlt.ne (by exact_mod_cast hc)
  let v : Vertex n → ℝ := fun p ↦ ((E.potential n p : ℤ) : ℝ)
  have hv : v = E.intCast.potential n := E.intCast_potential
  have hOrigin : v (Vertex.origin n) = 0 := by
    simpa [v] using congrArg (Int.cast (R := ℝ)) (E.potential_origin (n := n))
  have hBoundary : Cone.boundaryLinearMap n v = 0 := by
    rw [hv]
    exact E.intCast.boundaryLinearMap_potential_eq_zero (GridIncrements.intCast_closed hE) hB
  have hTight (r : RhombusIndex n) (hr : rhombusSlack r h.val = 0) : 0 ≤ rhombusSlack r v := by
    have hs := rhombusSlack_eq_neg_acute_incoming v r
    have hLabel : (fun e : GridEdge n ↦ e.signedLabel v) = fun e ↦ (edgeCrossing m t e : ℝ) := by
      funext e
      rw [← GridEdge.signedLabel_intCast, GridEdge.signedLabel_intCoordinatePotential _ hE]
    dsimp only at hs
    rw [hLabel, ht.triangleIncoming_eq, ht.triangleIncoming_eq] at hs
    rw [hs, neg_nonneg]
    exact_mod_cast ht.crossing_acute hr
  obtain ⟨ε, hε, g, hg⟩ := (exists_positiveStep_iff h v hOrigin hBoundary).mpr hTight
  rw [hu.elim g ⟨h, rfl⟩, left_eq_add, smul_eq_zero] at hg
  exact E.intCast.potential_ne_zero_of_increment_ne_zero (GridIncrements.intCast_closed hE)
    hNonzero (hv ▸ hg.resolve_left hε.ne')

end Potential

section Turns

open UnitHexagon

variable (H : UnitHexagon n)

private theorem sector_ne (k : Fin 6) : H.sector k ≠ H.sector (k - 1) := by
  fin_cases k <;> simp [sector]

private theorem flatSide_radialEdge {k : Fin 6} :
    DirectedTurn.FlatSide f (H.radialEdge k) ↔ rhombusSlack (H.radial k) f = 0 := by
  simp [DirectedTurn.FlatSide, radialEdge, GridEdge.dualRhombus_ofRhombus]

private theorem not_isCounterclockwise_clockwiseRadial (k : Fin 6) :
    ¬ (H.clockwiseRadial k).IsCounterclockwise := by
  simp only [DirectedTurn.IsCounterclockwise, clockwiseRadial]
  cases (H.radialEdge k).orientation <;> decide

private theorem not_isClockwise_inwardAcute (k : Fin 6) : ¬ (H.inwardAcute k).IsClockwise := by
  simp only [DirectedTurn.IsClockwise, inwardAcute]
  cases (H.radialEdge (k - 1)).orientation <;> decide

private theorem not_isClockwise_outwardAcute (k : Fin 6) :
    ¬ (H.outwardAcute k).IsClockwise := by
  simp only [DirectedTurn.IsClockwise, outwardAcute]
  cases (H.radialEdge (k + 1)).orientation <;> decide

private theorem allowed_inwardAcute {k : Fin 6} (hk : 0 < rhombusSlack (H.radial k) f) :
    (H.inwardAcute k).Allowed f := by
  intro _
  have hs : triangleSide (H.sector (k - 1)) (H.radialEdge k).orientation = H.radialEdge k := by
    have h := H.next_radialEdge_mem_sector (k - 1)
    rw [sub_add_cancel] at h
    exact triangleSide_eq_of_mem_triangleSides h
  have ho : (H.radialEdge (k - 1)).orientation.cw.cw = (H.radialEdge k).orientation := by
    rw [EdgeOrientation.cw_cw, H.radialEdge_orientation_ccw, sub_add_cancel]
  change ¬ DirectedTurn.FlatSide f (triangleSide (H.sector (k - 1)) _)
  simp only [inwardAcute, ho, hs, flatSide_radialEdge]
  exact hk.ne'

private theorem next_inward_clockwise {k l : Fin 6} (hl : k - 1 = l)
    (hk : 0 < rhombusSlack (H.radial k) f) : Next f (H.inwardAcute k) (H.clockwiseRadial l) := by
  subst hl
  exact ⟨⟨by simp, sector_ne H (k - 1)⟩, allowed_inwardAcute H hk,
    fun h ↦ (not_isClockwise_inwardAcute H k h).elim⟩

private theorem next_inward_outward {a : Fin 6} (hk : 0 < rhombusSlack (H.radial (a + 2)) f) :
    Next f (H.inwardAcute (a + 2)) (H.outwardAcute a) := by
  have h : a + 2 - 1 = a + 1 := by omega
  refine ⟨⟨by simp [h], ?_⟩, allowed_inwardAcute H hk,
    fun h ↦ (not_isClockwise_inwardAcute H _ h).elim⟩
  have := sector_ne H (a + 1)
  rwa [add_sub_cancel_right, ← h] at this

private theorem next_clockwise_clockwise {k l : Fin 6} (hl : k - 1 = l)
    (hk : 0 < rhombusSlack (H.radial l) f) :
    Next f (H.clockwiseRadial k) (H.clockwiseRadial l) := by
  subst hl
  exact ⟨⟨by simp, sector_ne H (k - 1)⟩,
    fun h ↦ (not_isCounterclockwise_clockwiseRadial H k h).elim,
    fun _ _ ↦ by rw [clockwiseRadial_exitSide, flatSide_radialEdge]; exact hk.ne'⟩

private theorem next_clockwise_outward (a : Fin 6) :
    Next f (H.clockwiseRadial (a + 2)) (H.outwardAcute a) := by
  have h : a + 2 - 1 = a + 1 := by omega
  refine ⟨⟨by simp [h], ?_⟩, fun h ↦ (not_isCounterclockwise_clockwiseRadial H _ h).elim,
    fun _ h ↦ (not_isClockwise_outwardAcute H _ h).elim⟩
  have := sector_ne H (a + 1)
  rwa [add_sub_cancel_right, ← h] at this

/-- The turns of both ends of an edge that mark the edge coincide. -/
private theorem inwardAcute_eq_outwardAcute {H H' : UnitHexagon n} {c : Fin 6}
    (h : UnitHalfEdgeStep H.center H'.center (radialHalfEdge c)) :
    H.inwardAcute c = H'.outwardAcute (c + 3) := by
  obtain ⟨j, i, hji, hi⟩ := H
  obtain ⟨j', i', hji', hi'⟩ := H'
  fin_cases c <;> obtain ⟨h₁, h₂⟩ := h <;> simp only [center, Vertex.chart] at h₁ h₂ <;>
    first
    | (obtain rfl : j' = j + 1 := by omega); (obtain rfl : i' = i + 1 := by omega); rfl
    | (obtain rfl : j' = j + 1 := by omega); (obtain rfl : i' = i := by omega); rfl
    | (obtain rfl : j' = j := by omega); (obtain rfl : i' = i + 1 := by omega); rfl
    | (obtain rfl : j = j' + 1 := by omega); (obtain rfl : i = i' + 1 := by omega); rfl
    | (obtain rfl : j = j' + 1 := by omega); (obtain rfl : i = i' := by omega); rfl
    | (obtain rfl : j = j' := by omega); (obtain rfl : i = i' + 1 := by omega); rfl

/-- An admissible turn at the center of a hexagon is a walk through the triangles on one side. -/
private theorem transGen_next_of_admissibleTurn {a c : Fin 6}
    (hTurn : AdmissibleTurn f H.center a c) (hc : 0 < weight f H.center (radialHalfEdge c)) :
    Relation.TransGen (Next f) (H.inwardAcute c) (H.outwardAcute a) := by
  simp only [AdmissibleTurn, weight, ← H.radialSlack_eq_halfEdgeWeight] at hTurn hc
  rcases hTurn with rfl | rfl | ⟨rfl, h₂⟩ | ⟨rfl, h₂, h₃⟩ | ⟨rfl, h₂, h₃, h₄⟩
  · exact .single (next_inward_outward H hc)
  · exact .head (next_inward_clockwise H (by omega) hc) (.single (next_clockwise_outward H a))
  · exact .head (next_inward_clockwise H (l := a + 3) (by omega) hc) <|
      .head (next_clockwise_clockwise H (by omega) h₂) (.single (next_clockwise_outward H a))
  · exact .head (next_inward_clockwise H (l := a + 4) (by omega) hc) <|
      .head (next_clockwise_clockwise H (by omega) h₃) <|
      .head (next_clockwise_clockwise H (by omega) h₂) (.single (next_clockwise_outward H a))
  · exact .head (next_inward_clockwise H (l := c + 5) (by omega) hc) <|
      .head (next_clockwise_clockwise H (by omega) h₄) <|
      .head (next_clockwise_clockwise H (by omega) h₃) <|
      .head (next_clockwise_clockwise H (by omega) h₂) (.single (next_clockwise_outward H c))

end Turns

section Main

variable {T : DiagramTriple} {h : Hive n ℝ}

/-- The hive of an LR-one triple is the restriction of a rigid hive on a larger triangle in which
all old lattice points are interior. -/
private theorem exists_rigid_extension (hN : ∀ r, (T.diagram r).colLen 0 ≤ n)
    (hOne : LR.coefficient T.left T.right T.output = 1)
    (hPos : h.val ∈ Cone.positiveHiveLabels n)
    (hBoundary : boundary h = realBoundary (shapeBoundary n T.left T.right T.output)) :
    ∃ g : Hive (n + 3) ℝ, Subsingleton (Fibre (boundary g)) ∧
      ∀ p e, weight g.val (interiorizeVertex p) e = weight h.val p e := by
  obtain ⟨g, -, hu, hg⟩ := exists_interiorizedHive_of_coefficient_eq_one (hN .left) (hN .right)
    (hN .output) hOne hPos hBoundary
  refine ⟨g, hu, fun p e ↦ ?_⟩
  rw [weight, hg]
  exact LatticeDensities.vertexHalfEdgeWeight_interiorize
    (positiveLabelsEquivLatticeMeasures n ⟨h.val, hPos⟩).property.1 p e

/-- The support of the measure of an LR-one triple contains no closed walk with
admissible turns. -/
theorem not_transGen_walkStep (hN : ∀ r, (T.diagram r).colLen 0 ≤ n)
    (hOne : LR.coefficient T.left T.right T.output = 1)
    (hPos : h.val ∈ Cone.positiveHiveLabels n)
    (hBoundary : boundary h = realBoundary (shapeBoundary n T.left T.right T.output))
    (s : Vertex n × Fin 6) : ¬ Relation.TransGen (WalkStep h.val) s s := by
  intro hs
  obtain ⟨g, hu, hg⟩ := exists_rigid_extension hN hOne hPos hBoundary
  choose H hH using fun p : Vertex n ↦
    UnitHexagon.exists_center_of_isInterior (interiorizeVertex_isInterior p)
  have hLoop : Relation.TransGen (Function.swap (Next g.val))
      ((H s.1).outwardAcute s.2) ((H s.1).outwardAcute s.2) := by
    refine hs.lift' (fun s ↦ (H s.1).outwardAcute s.2) fun s t ⟨c, hTurn, hc, hStep, ht⟩ ↦ ?_
    have hw (e : VertexHalfEdge EdgeOrientation) :
        weight g.val (H s.1).center e = weight h.val s.1 e := by rw [hH, hg]
    rw [Function.onFun, Relation.transGen_swap, ht, ← inwardAcute_eq_outwardAcute (H := H s.1)
      (by rw [hH, hH]; exact hStep.interiorize)]
    exact transGen_next_of_admissibleTurn _ (by simpa only [AdmissibleTurn, hw] using hTurn)
      (by rwa [hw])
  obtain ⟨m, t, ht⟩ := exists_isLoop_of_transGen (Relation.transGen_swap.mp hLoop)
  exact ht.false_of_subsingleton_fibre hu

/-- At every lattice point, one of the six half-edges is missing. -/
theorem exists_weight_eq_zero (hN : ∀ r, (T.diagram r).colLen 0 ≤ n)
    (hOne : LR.coefficient T.left T.right T.output = 1)
    (hPos : h.val ∈ Cone.positiveHiveLabels n)
    (hBoundary : boundary h = realBoundary (shapeBoundary n T.left T.right T.output))
    (p : Vertex n) : ∃ e, weight h.val p e = 0 := by
  obtain ⟨g, hu, hg⟩ := exists_rigid_extension hN hOne hPos hBoundary
  obtain ⟨e, he⟩ := exists_zero_halfEdgeWeight_of_subsingleton_fibre hu (interiorizeVertex p)
  exact ⟨e, (hg p e).symm.trans he⟩

end Main

end QtSelection.ContentRule
