import QtSelection.LR.Hive.Fulton.BinaryPotential

/-!
# Directed turn traces and contiguous cycle extraction

A turn crosses a triangle between two distinct sides. On the subdivided
dual graph it is a walk of length two. A trace without immediate reversal
contains a contiguous simple cycle as soon as a vertex repeats. The
extracted trace retains all its internal directed turns. Only the closing
pair of darts can be new.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation SimpleGraph

variable {n : ℕ}

abbrev TurnVertex (n : ℕ) := GridEdge n ⊕ UnitTriangle n

abbrev turnGraph (n : ℕ) : SimpleGraph (TurnVertex n) := (fullTrianglePorts n).graph

theorem turnGraph_adj_iff (e : GridEdge n) (t : UnitTriangle n) :
    (turnGraph n).Adj (.inl e) (.inr t) ↔ e ∈ triangleSides t := by
  rw [← mem_incidentTriangles_iff]
  change (fullTrianglePorts n).incident e t ↔ t ∈ e.incidentTriangles
  unfold PiecePorts.incident GridEdge.incidentTriangles
  change (Sum.inl e.upTriangle = t ∨
    e.dualRhombus.map (fun r ↦ (rhombusTriangles r).2) = some t) ↔ _
  cases e.dualRhombus <;> simp [eq_comm]

/-- A directed turn through a small triangle, recording its entry and exit
side orientations. -/
@[ext]
structure DirectedTurn (n : ℕ) where
  triangle : UnitTriangle n
  entry : EdgeOrientation
  exit : EdgeOrientation
  entry_ne_exit : entry ≠ exit

namespace DirectedTurn

def entrySide (t : DirectedTurn n) : GridEdge n := triangleSide t.triangle t.entry

def exitSide (t : DirectedTurn n) : GridEdge n := triangleSide t.triangle t.exit

theorem entrySide_ne_exitSide (t : DirectedTurn n) : t.entrySide ≠ t.exitSide := by
  intro he
  exact t.entry_ne_exit (by
    simpa only [entrySide, exitSide, triangleSide_orientation] using congrArg GridEdge.orientation he)

def entryDart (t : DirectedTurn n) : (turnGraph n).Dart :=
  ⟨(.inl t.entrySide, .inr t.triangle),
    (turnGraph_adj_iff _ _).mpr (triangleSide_mem_triangleSides _ _)⟩

def exitDart (t : DirectedTurn n) : (turnGraph n).Dart :=
  ⟨(.inr t.triangle, .inl t.exitSide),
    ((turnGraph_adj_iff _ _).mpr (triangleSide_mem_triangleSides _ _)).symm⟩

/-- The two darts of the turn as an actual walk in the subdivided graph. -/
def walk (t : DirectedTurn n) : (turnGraph n).Walk (.inl t.entrySide) (.inl t.exitSide) :=
  .cons t.entryDart.adj (.cons t.exitDart.adj .nil)

@[simp] theorem darts_walk (t : DirectedTurn n) : t.walk.darts = [t.entryDart, t.exitDart] := rfl

/-- Two turns follow each other across an interior side shared by distinct
triangles. -/
def Follows (t u : DirectedTurn n) : Prop := t.exitSide = u.entrySide ∧ t.triangle ≠ u.triangle

/-- Both darts of the turn are in the oriented support of the real side
assignment. -/
def Supported (f : GridEdge n → ℝ) (t : DirectedTurn n) : Prop :=
  0 < triangleIncoming f t.triangle t.entry ∧ triangleIncoming f t.triangle t.exit < 0

/-- Occurrence as an adjacent directed pair in an open trace. -/
def Occurs {a b : TurnVertex n} (t : DirectedTurn n) (p : (turnGraph n).Walk a b) : Prop :=
  [t.entryDart, t.exitDart] <:+: p.darts

theorem Occurs.mono {a b x y : TurnVertex n} {t : DirectedTurn n}
    {p : (turnGraph n).Walk a b} {q : (turnGraph n).Walk x y}
    (hOcc : t.Occurs p) (hSub : p.IsSubwalk q) : t.Occurs q :=
  hOcc.trans hSub.darts_isInfix

/-- The two darts spanning the splice when a closed trace is read cyclically. -/
def AtSplice {a : TurnVertex n} (t : DirectedTurn n) (p : (turnGraph n).Walk a a)
    (hp : ¬ p.Nil) : Prop := t.entryDart = p.lastDart hp ∧ t.exitDart = p.firstDart hp

/-- Cyclic turns either occur inside the linear trace or cross its splice. -/
def OccursCyclically {a : TurnVertex n} (t : DirectedTurn n) (p : (turnGraph n).Walk a a)
    (hp : ¬ p.Nil) : Prop := t.Occurs p ∨ t.AtSplice p hp

end DirectedTurn

section GeneralTrace

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- Consecutive darts do not traverse the same edge back in the opposite
direction. -/
def NoImmediateReversal (p : G.Walk u v) : Prop :=
  p.darts.IsChain fun d e ↦ d.fst ≠ e.snd

theorem NoImmediateReversal.subwalk {u' v' : V} {p : G.Walk u v} {q : G.Walk u' v'}
    (h : NoImmediateReversal p) (hq : q.IsSubwalk p) : NoImmediateReversal q :=
  h.infix hq.darts_isInfix

/-- A nonempty closed walk without an immediate reversal has at least three darts. -/
theorem closed_length_ge_three {u : V} {p : G.Walk u u}
    (hp : ¬ p.Nil) (hNo : NoImmediateReversal p) : 3 ≤ p.length := by
  have hPos := Walk.not_nil_iff_lt_length.mp hp
  by_contra! hl
  rcases (show p.length = 1 ∨ p.length = 2 by omega) with h1 | h2
  · have hEdge := p.adj_getVert_succ (i := 0) (by omega)
    rw [show 0 + 1 = 1 from rfl, p.getVert_zero, p.getVert_of_length_le (by omega)] at hEdge
    exact hEdge.ne rfl
  · have hd : 0 + 1 < p.darts.length := by simp [h2]
    have hFirst := List.isChain_iff_getElem.mp hNo 0 hd
    rw [Walk.darts_getElem_eq_getVert, Walk.darts_getElem_eq_getVert] at hFirst
    apply hFirst
    change p.getVert 0 = p.getVert 2
    rw [p.getVert_zero, p.getVert_of_length_le (by omega)]

end GeneralTrace

namespace DirectedTurn

theorem walk_noImmediateReversal (t : DirectedTurn n) : NoImmediateReversal t.walk := by
  simp [NoImmediateReversal, List.isChain_cons_cons, entryDart, exitDart, t.entrySide_ne_exitSide]

theorem eq_of_darts_eq {t u : DirectedTurn n} (hEntry : t.entryDart = u.entryDart)
    (hExit : t.exitDart = u.exitDart) : t = u := by
  have ht : t.triangle = u.triangle := Sum.inr.inj (congrArg (·.snd) hEntry)
  have he : t.entrySide = u.entrySide := Sum.inl.inj (congrArg (·.fst) hEntry)
  have hx : t.exitSide = u.exitSide := Sum.inl.inj (congrArg (·.snd) hExit)
  apply DirectedTurn.ext ht
  · simpa only [entrySide, triangleSide_orientation] using congrArg GridEdge.orientation he
  · simpa only [exitSide, triangleSide_orientation] using congrArg GridEdge.orientation hx

end DirectedTurn

section CycleFlow

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}

private theorem walkFlow_one_of_dart_mem {p : G.Walk u v} (hp : p.IsTrail)
    {d : G.Dart} (hd : d ∈ p.darts) : walkFlow (1 : ℤ) p d.fst d.snd = 1 := by
  induction p with
  | nil => simp at hd
  | @cons a b z hab p ih =>
    obtain ⟨hp, hEdge⟩ := (Walk.isTrail_cons hab p).mp hp
    rw [Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · have hz := walkFlow_eq_zero_of_not_mem_edges (1 : ℤ) p hEdge
      change ((if a = a ∧ b = b then (1 : ℤ) else 0) -
        (if a = b ∧ b = a then 1 else 0)) + walkFlow 1 p a b = 1
      simp [hab.ne, hz]
    · have hNe : d.edge ≠ s(a, b) := by
        intro hEq
        exact hEdge (by rw [← hEq, Walk.edges_eq_map_darts]; exact List.mem_map.mpr ⟨d, hd, rfl⟩)
      have hFw : ¬ (d.fst = a ∧ d.snd = b) := fun h ↦ hNe (Sym2.eq_iff.mpr (Or.inl h))
      have hBw : ¬ (d.fst = b ∧ d.snd = a) := fun h ↦ hNe (Sym2.eq_iff.mpr (Or.inr h))
      change ((if d.fst = a ∧ d.snd = b then (1 : ℤ) else 0) -
        (if d.fst = b ∧ d.snd = a then 1 else 0)) + walkFlow 1 p d.fst d.snd = 1
      simp [hFw, hBw, ih hp hd]

/-- On a trail, an ordered pair carries one unit in the direction of its
dart, one unit in reverse, or zero if its edge is unused. -/
theorem walkFlow_unit_cases {p : G.Walk u v} (hp : p.IsTrail) (a b : V) :
    walkFlow (1 : ℤ) p a b = 0 ∨
      (walkFlow (1 : ℤ) p a b = 1 ∧ ∃ d ∈ p.darts, d.fst = a ∧ d.snd = b) ∨
      (walkFlow (1 : ℤ) p a b = -1 ∧ ∃ d ∈ p.darts, d.fst = b ∧ d.snd = a) := by
  by_cases h : s(a, b) ∈ p.edges
  · rw [Walk.edges_eq_map_darts] at h
    obtain ⟨d, hd, he⟩ := List.mem_map.mp h
    have hOne := walkFlow_one_of_dart_mem hp hd
    rcases Sym2.eq_iff.mp he with hD | hD
    · exact Or.inr (Or.inl ⟨by simpa only [hD.1, hD.2] using hOne, d, hd, hD⟩)
    · have hRev : walkFlow (1 : ℤ) p b a = 1 := by simpa only [hD.1, hD.2] using hOne
      rw [walkFlow_reverse_pair] at hRev
      exact Or.inr (Or.inr ⟨by omega, d, hd, hD⟩)
  · exact Or.inl (walkFlow_eq_zero_of_not_mem_edges 1 p h)

omit [DecidableEq V] in
private theorem eq_of_map_eq_of_mem_nodup {A B : Type*} {l : List A} {f : A → B}
    (h : (l.map f).Nodup) {x y : A} (hx : x ∈ l) (hy : y ∈ l) (he : f x = f y) : x = y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hi' : i < (l.map f).length := by simpa only [List.length_map] using hi
  have hj' : j < (l.map f).length := by simpa only [List.length_map] using hj
  have hEq : (l.map f)[i]'hi' = (l.map f)[j]'hj' := by
    simpa only [List.getElem_map] using he
  have hI : i = j := h.getElem_inj_iff.mp hEq
  subst j
  rfl

/-- A dart is used in the trace precisely when its oriented pair has unit
flow. This distinguishes the two traversal directions. -/
theorem dart_mem_iff_walkFlow_eq_one {p : G.Walk u v} (hp : p.IsTrail) (d : G.Dart) :
    d ∈ p.darts ↔ walkFlow (1 : ℤ) p d.fst d.snd = 1 := by
  refine ⟨walkFlow_one_of_dart_mem hp, fun h ↦ ?_⟩
  rcases walkFlow_unit_cases hp d.fst d.snd with h0 | ⟨_, e, he, hEq⟩ | ⟨hN, _⟩
  · omega
  · have hd : e = d := by
      apply Dart.ext
      exact Prod.ext hEq.1 hEq.2
    simpa only [hd] using he
  · omega

omit [DecidableEq V] in
/-- Two used darts at a common vertex of a simple cycle occur consecutively
in its linear list, or they straddle its closing splice. -/
theorem cycle_adjacent_darts_infix_or_splice {a : V} {p : G.Walk a a} (hp : p.IsCycle)
    {d e : G.Dart} (hd : d ∈ p.darts) (he : e ∈ p.darts) (hAdj : d.snd = e.fst) :
    [d, e] <:+: p.darts ∨ d = p.lastDart hp.not_nil ∧ e = p.firstDart hp.not_nil := by
  obtain ⟨i, hi, hD⟩ := List.getElem_of_mem hd
  have hOut : (p.darts.map (·.fst)).Nodup := by rw [Walk.map_fst_darts]; exact hp.nodup_dropLast_support
  by_cases hNext : i + 1 < p.darts.length
  · have ha := List.isChain_iff_getElem.mp p.isChain_dartAdj_darts i hNext
    change p.darts[i].snd = p.darts[i + 1].fst at ha
    rw [hD] at ha
    have hE : p.darts[i + 1] = e :=
      eq_of_map_eq_of_mem_nodup hOut (List.getElem_mem hNext) he (ha.symm.trans hAdj)
    left
    apply List.infix_iff_getElem?.mpr
    have hLen := p.length_darts
    refine ⟨i, by simp; omega, ?_⟩
    intro j hj
    have hj' : j < 2 := by simpa using hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simpa only [Nat.zero_add, List.getElem_cons_zero] using
      (getElem?_pos p.darts i hi).trans (congrArg some hD)
    · simpa only [show 1 + i = i + 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero] using
        (getElem?_pos p.darts (i + 1) hNext).trans (congrArg some hE)
  · have hPos : 0 < p.darts.length := by omega
    have hLastIdx : p.darts.length - 1 = i := by omega
    have hLast : d = p.lastDart hp.not_nil := by
      subst i
      rw [Walk.lastDart_eq hp.not_nil hPos]
      exact hD.symm
    have hE : e = p.firstDart hp.not_nil := by
      apply eq_of_map_eq_of_mem_nodup hOut he (p.firstDart_mem_darts hp.not_nil)
      rw [← hAdj, hLast]
      rfl
    exact Or.inr ⟨hLast, hE⟩

/-- A balanced skew flow supported on a simple cycle has the same value
on every dart in the cyclic orientation. -/
theorem flow_constant_on_simpleCycle [Fintype V] {a : V} {p : G.Walk a a} (hp : p.IsCycle)
    (H : V → V → ℝ) (hSkew : ∀ x y, H y x = -H x y)
    (hSum : ∀ x, ∑ y, H x y = 0)
    (hSupport : ∀ x y, s(x, y) ∉ p.edges → H x y = 0)
    {d e : G.Dart} (hd : d ∈ p.darts) (he : e ∈ p.darts) : H d.fst d.snd = H e.fst e.snd := by
  classical
  have hIn : (p.darts.map (·.snd)).Nodup := by rw [Walk.map_snd_darts]; exact hp.support_nodup
  have hOut : (p.darts.map (·.fst)).Nodup := by rw [Walk.map_fst_darts]; exact hp.nodup_dropLast_support
  let weight (x : G.Dart) := H x.fst x.snd
  have hLocal (x y : G.Dart) (hx : x ∈ p.darts) (hy : y ∈ p.darts)
      (hAdj : G.DartAdj x y) : weight x = weight y := by
    change x.snd = y.fst at hAdj
    have hNe : x.fst ≠ y.snd := by
      intro hSame
      have hX := walkFlow_one_of_dart_mem hp.isTrail hx
      have hY := walkFlow_one_of_dart_mem hp.isTrail hy
      rw [← hAdj, ← hSame, walkFlow_reverse_pair, hX] at hY
      omega
    have hOthers (z : V) (hz : z ∉ ({x.fst, y.snd} : Finset V)) : H x.snd z = 0 := by
      apply hSupport
      rw [Walk.edges_eq_map_darts]
      rintro hEdge
      obtain ⟨t, ht, hT⟩ := List.mem_map.mp hEdge
      rcases Sym2.eq_iff.mp hT with hT | hT
      · have hUni := eq_of_map_eq_of_mem_nodup hOut ht hy (hT.1.trans hAdj)
        exact hz (by simp [hUni, ← hT.2])
      · have hUni := eq_of_map_eq_of_mem_nodup hIn ht hx hT.2
        exact hz (by simp [hUni, ← hT.1])
    have hb : ∑ z ∈ ({x.fst, y.snd} : Finset V), H x.snd z = 0 := by
      rw [Finset.sum_subset (Finset.subset_univ _) (fun z _ ↦ hOthers z)]
      exact hSum _
    rw [Finset.sum_pair hNe, hSkew x.fst x.snd, hAdj] at hb
    change H x.fst x.snd = H y.fst y.snd
    rw [← hAdj] at hb
    rw [← hAdj]
    linarith only [hb]
  have hChain : p.darts.IsChain (fun x y ↦ weight x = weight y) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    exact hLocal _ _ (List.getElem_mem (by omega)) (List.getElem_mem _)
      (List.isChain_iff_getElem.mp p.isChain_dartAdj_darts i hi)
  have hMap : (p.darts.map weight).IsChain (· = ·) := (List.isChain_map weight).mpr hChain
  have hd' : weight d ∈ p.darts.map weight := List.mem_map.mpr ⟨d, hd, rfl⟩
  have he' : weight e ∈ p.darts.map weight := List.mem_map.mpr ⟨e, he, rfl⟩
  cases hh : p.darts.map weight with
  | nil => rw [hh] at hd'; simp at hd'
  | cons value values =>
    rw [hh] at hMap hd' he'
    have hs := List.isChain_cons_eq_iff_eq_replicate.mp hMap
    have hMember (x : ℝ) (hx : x ∈ value :: values) : x = value := by
      rcases List.mem_cons.mp hx with h | h
      · exact h
      · rw [hs] at h
        exact (List.mem_replicate.mp h).2
    exact (hMember _ hd').trans (hMember _ he').symm

end CycleFlow

section NativeCycle

variable {w : TurnVertex n}

/-- Reading the signed flow of a simple cycle at both halves of a turn
recovers exactly an occurrence of that turn in the cyclic trace. -/
theorem occursCyclically_iff_turn_flow {p : (turnGraph n).Walk w w} (hp : p.IsCycle)
    (turn : DirectedTurn n) : turn.OccursCyclically p hp.not_nil ↔
      walkFlow (1 : ℤ) p turn.entryDart.fst turn.entryDart.snd = 1 ∧
        walkFlow (1 : ℤ) p turn.exitDart.fst turn.exitDart.snd = 1 := by
  rw [← dart_mem_iff_walkFlow_eq_one hp.isTrail turn.entryDart,
    ← dart_mem_iff_walkFlow_eq_one hp.isTrail turn.exitDart]
  constructor
  · rintro (h | ⟨hE, hX⟩)
    · exact ⟨h.subset (by simp), h.subset (by simp)⟩
    · rw [hE, hX]
      exact ⟨p.lastDart_mem_darts _, p.firstDart_mem_darts _⟩
  · rintro ⟨he, hx⟩
    exact cycle_adjacent_darts_infix_or_splice hp he hx rfl

/-- Read a closed trace as signed unit values on the sides it crosses. -/
def cycleSideAssignment (p : (turnGraph n).Walk w w) : GridEdge n → ℤ :=
  (fullTrianglePorts n).sideFlow (walkFlow (1 : ℤ) p)

theorem cycleSideAssignment_boundary (p : (turnGraph n).Walk w w) (e : GridEdge n)
    (he : e.dualRhombus = none) : cycleSideAssignment p e = 0 := by
  exact (fullTrianglePorts n).sideFlow_eq_zero_of_down_none
    (fun u ↦ by rw [sum_neighbor_walkFlow, sub_self]) ((fullTrianglePorts_down_none_iff e).mpr he)

theorem cycleSideAssignment_closed (p : (turnGraph n).Walk w w) (t : UnitTriangle n) :
    ∑ d : EdgeOrientation, cycleSideAssignment p (triangleSide t d) = 0 := by
  apply (fullTrianglePorts_balance_iff (cycleSideAssignment p)).mp _ t
  exact (fullTrianglePorts n).sum_sideFlow_at_port (walkFlow_reverse_pair (1 : ℤ) p)
    (fun _ _ ↦ walkFlow_eq_zero_of_not_adj 1 p) (fun u ↦ by rw [sum_neighbor_walkFlow, sub_self])

theorem cycleSideAssignment_unit (p : (turnGraph n).Walk w w) (hp : p.IsCycle) (e : GridEdge n) :
    -1 ≤ cycleSideAssignment p e ∧ cycleSideAssignment p e ≤ 1 := by
  rcases walkFlow_unit_cases hp.isTrail (.inl e) (.inr ((fullTrianglePorts n).up e)) with z | ⟨z, _⟩ | ⟨z, _⟩ <;>
    change -1 ≤ walkFlow 1 p (.inl e) (.inr ((fullTrianglePorts n).up e)) ∧
      walkFlow 1 p (.inl e) (.inr ((fullTrianglePorts n).up e)) ≤ 1 <;> omega

theorem cycleSideAssignment_nonzero (p : (turnGraph n).Walk w w) (hp : p.IsCycle) :
    ∃ e, cycleSideAssignment p e ≠ 0 := by
  obtain ⟨a, b, hab, hVal⟩ := exists_adj_walkFlow_eq_of_isCycle (1 : ℤ) hp
  exact (fullTrianglePorts n).exists_sideFlow_ne_zero_of_nonzero (walkFlow_reverse_pair (1 : ℤ) p)
    (fun _ _ ↦ walkFlow_eq_zero_of_not_adj 1 p) (fun u ↦ by rw [sum_neighbor_walkFlow, sub_self])
    ⟨a, b, hab, hVal.symm ▸ one_ne_zero⟩

/-- The side assignment of the actual truncated simple cycle is support
minimal. Any closed boundary-zero restriction that uses an edge must use
the entire cycle in its original orientation. -/
theorem cycleSideAssignment_support_minimal (p : (turnGraph n).Walk w w) (hp : p.IsCycle)
    (η : GridEdge n → ℤ) (hBorder : ∀ e, e.dualRhombus = none → η e = 0)
    (hClosed : ∀ t, ∑ d : EdgeOrientation, η (triangleSide t d) = 0)
    (hNonzero : ∃ e, η e ≠ 0) (hRestrict : ∀ e, η e = 0 ∨ η e = cycleSideAssignment p e) :
    ∀ e, cycleSideAssignment p e ≠ 0 → η e ≠ 0 := by
  let g := fullTrianglePorts n
  let C := walkFlow (1 : ℤ) p
  let H := fromSideAssignment g (fun e ↦ (η e : ℝ))
  have hH : ∀ x y, H y x = -H x y := fromSideAssignment_skew g (fun e ↦ (η e : ℝ))
  have hSum : ∀ a, ∑ b, H a b = 0 := fromSideAssignment_balance g _
    (fun e he ↦ by exact_mod_cast hBorder e ((fullTrianglePorts_down_none_iff e).mp he))
    (fun t ↦ by exact_mod_cast ((fullTrianglePorts_balance_iff η).mpr hClosed t))
  have hCompare (e : GridEdge n) (t : UnitTriangle n) : H (.inl e) (.inr t) = 0 ∨
      H (.inl e) (.inr t) = (C (.inl e) (.inr t) : ℝ) := by
    have hc := g.flow_side_port_eq (F := C) (fun _ _ ↦ walkFlow_eq_zero_of_not_adj 1 p)
      (fun a ↦ by rw [sum_neighbor_walkFlow, sub_self]) e t
    change ((if g.up e = t then (η e : ℝ) else 0) - (if g.down e = some t then (η e : ℝ) else 0)) = 0 ∨
      ((if g.up e = t then (η e : ℝ) else 0) - (if g.down e = some t then (η e : ℝ) else 0)) =
        (C (.inl e) (.inr t) : ℝ)
    rcases hRestrict e with h0 | he
    · left
      rw [h0, Int.cast_zero]
      simp
    · right
      change η e = g.sideFlow C e at he
      rw [he, hc]
      split_ifs <;> simp
  have hSupport (x y : TurnVertex n) (h : s(x, y) ∉ p.edges) : H x y = 0 := by
    rcases x with e | t <;> rcases y with e' | t'
    · rfl
    · rcases hCompare e t' with h0 | hn
      · exact h0
      · have hz : C (.inl e) (.inr t') = 0 := walkFlow_eq_zero_of_not_mem_edges _ _ h
        rw [hn, hz, Int.cast_zero]
    · have hOther : s((.inl e' : TurnVertex n), .inr t) ∉ p.edges := by rwa [Sym2.eq_swap]
      rcases hCompare e' t with h0 | hn
      · rw [hH, h0, neg_zero]
      · have hz : C (.inl e') (.inr t) = 0 := walkFlow_eq_zero_of_not_mem_edges _ _ hOther
        rw [hH, hn, hz, Int.cast_zero, neg_zero]
    · rfl
  have hRead (e : GridEdge n) : H (.inl e) (.inr (g.up e)) = (η e : ℝ) :=
    fromSideAssignment_read g (fun e ↦ (η e : ℝ)) e
  obtain ⟨e₀, he₀⟩ := hNonzero
  have hUsed : s((.inl e₀ : TurnVertex n), .inr (g.up e₀)) ∈ p.edges := by
    by_contra hn
    have h0 := hSupport _ _ hn
    rw [hRead, Int.cast_eq_zero] at h0
    exact he₀ h0
  have hNonzeroDart : ∃ d ∈ p.darts, H d.fst d.snd ≠ 0 := by
    rw [Walk.edges_eq_map_darts] at hUsed
    obtain ⟨d, hd, hE⟩ := List.mem_map.mp hUsed
    refine ⟨d, hd, fun h0 ↦ he₀ ?_⟩
    rcases Sym2.eq_iff.mp hE with h1 | h1
    · rwa [h1.1, h1.2, hRead, Int.cast_eq_zero] at h0
    · rwa [h1.1, h1.2, hH, hRead, neg_eq_zero, Int.cast_eq_zero] at h0
  obtain ⟨d, hd, hD⟩ := hNonzeroDart
  intro e he h0
  have hEdge : s((.inl e : TurnVertex n), .inr (g.up e)) ∈ p.edges := by
    by_contra hn
    exact he (walkFlow_eq_zero_of_not_mem_edges _ _ hn)
  rw [Walk.edges_eq_map_darts] at hEdge
  obtain ⟨d', hd', hE⟩ := List.mem_map.mp hEdge
  have hVal := flow_constant_on_simpleCycle hp H hH hSum hSupport hd hd'
  apply hD
  rw [hVal]
  rcases Sym2.eq_iff.mp hE with h1 | h1
  · rw [h1.1, h1.2, hRead, h0, Int.cast_zero]
  · rw [h1.1, h1.2, hH, hRead, h0, Int.cast_zero, neg_zero]

/-- The normalized integral potential of a closed trace. -/
def cyclePotential (p : (turnGraph n).Walk w w) : Vertex n → ℤ :=
  (GridEdge.intCoordinateIncrements (cycleSideAssignment p)).potential n

@[simp] theorem signedLabel_cyclePotential (p : (turnGraph n).Walk w w) (e : GridEdge n) :
    e.signedLabel (cyclePotential p) = cycleSideAssignment p e :=
  GridEdge.signedLabel_intCoordinatePotential _
    (GridEdge.intCoordinateIncrements_closed _ (cycleSideAssignment_closed p)) e

private theorem fromSideAssignment_of_cyclePotential (p : (turnGraph n).Walk w w)
    (a b : TurnVertex n) :
    fromSideAssignment (fullTrianglePorts n)
      (fun e ↦ ((e.signedLabel (cyclePotential p) : ℤ) : ℝ)) a b =
      ((walkFlow (1 : ℤ) p a b : ℤ) : ℝ) := by
  let g := fullTrianglePorts n
  let C := walkFlow (1 : ℤ) p
  let f : GridEdge n → ℝ := fun e ↦ ((e.signedLabel (cyclePotential p) : ℤ) : ℝ)
  have hCross (e : GridEdge n) (t : UnitTriangle n) :
      fromSideAssignment g f (.inl e) (.inr t) = (C (.inl e) (.inr t) : ℝ) := by
    have hc := g.flow_side_port_eq (F := C) (fun _ _ ↦ walkFlow_eq_zero_of_not_adj 1 p)
      (fun a ↦ by rw [sum_neighbor_walkFlow, sub_self]) e t
    change ((if g.up e = t then ((e.signedLabel (cyclePotential p) : ℤ) : ℝ) else 0) -
      (if g.down e = some t then ((e.signedLabel (cyclePotential p) : ℤ) : ℝ) else 0)) =
        (C (.inl e) (.inr t) : ℝ)
    rw [signedLabel_cyclePotential, show cycleSideAssignment p e = g.sideFlow C e from rfl, hc]
    split_ifs <;> simp
  rcases a with e | t <;> rcases b with e' | t'
  · have hz := walkFlow_eq_zero_of_not_adj (1 : ℤ) p (g.not_adj_sides e e')
    change (0 : ℝ) = (C (.inl e) (.inl e') : ℝ)
    exact_mod_cast hz.symm
  · exact hCross e t'
  · change fromSideAssignment g f (.inr t) (.inl e') = (C (.inr t) (.inl e') : ℝ)
    rw [fromSideAssignment_skew, hCross]
    have hRev : C (.inr t) (.inl e') = -C (.inl e') (.inr t) := walkFlow_reverse_pair 1 p _ _
    rw [hRev, Int.cast_neg]
  · have hz := walkFlow_eq_zero_of_not_adj (1 : ℤ) p (g.not_adj_ports t t')
    change (0 : ℝ) = (C (.inr t) (.inr t') : ℝ)
    exact_mod_cast hz.symm

/-- The turns of a selected simple cycle are exactly the supported turns
of its integrated integer potential. -/
theorem occursCyclically_iff_supported_cyclePotential {p : (turnGraph n).Walk w w}
    (hp : p.IsCycle) (turn : DirectedTurn n) :
    turn.OccursCyclically p hp.not_nil ↔
      turn.Supported (fun e ↦ ((e.signedLabel (cyclePotential p) : ℤ) : ℝ)) := by
  rw [occursCyclically_iff_turn_flow hp, DirectedTurn.Supported,
    triangleIncoming_eq_incidence_flow _ _ turn.entry, triangleIncoming_eq_incidence_flow _ _ turn.exit,
    fromSideAssignment_of_cyclePotential, fromSideAssignment_of_cyclePotential]
  let C := walkFlow (1 : ℤ) p
  change (C turn.entryDart.fst turn.entryDart.snd = 1 ∧ C turn.exitDart.fst turn.exitDart.snd = 1) ↔
    (0 < (C turn.entryDart.fst turn.entryDart.snd : ℝ) ∧ (C turn.exitDart.snd turn.exitDart.fst : ℝ) < 0)
  have hRev : C turn.exitDart.snd turn.exitDart.fst = -C turn.exitDart.fst turn.exitDart.snd :=
    walkFlow_reverse_pair 1 p _ _
  rw [hRev, Int.cast_neg, neg_neg_iff_pos]
  constructor
  · rintro ⟨h₁, h₂⟩
    norm_num [h₁, h₂]
  · rintro ⟨h₁, h₂⟩
    have h₁' : 0 < C turn.entryDart.fst turn.entryDart.snd := by exact_mod_cast h₁
    have h₂' : 0 < C turn.exitDart.fst turn.exitDart.snd := by exact_mod_cast h₂
    constructor
    · rcases walkFlow_unit_cases hp.isTrail turn.entryDart.fst turn.entryDart.snd with h | ⟨h, _⟩ | ⟨h, _⟩ <;>
        change 0 < walkFlow 1 p turn.entryDart.fst turn.entryDart.snd at h₁' <;> omega
    · rcases walkFlow_unit_cases hp.isTrail turn.exitDart.fst turn.exitDart.snd with h | ⟨h, _⟩ | ⟨h, _⟩ <;>
        change 0 < walkFlow 1 p turn.exitDart.fst turn.exitDart.snd at h₂' <;> omega

theorem cyclePotential_zeroBorder (p : (turnGraph n).Walk w w) : ZeroBorder (cyclePotential p) := by
  let increments := GridEdge.intCoordinateIncrements (cycleSideAssignment p)
  have hI := GridEdge.intCoordinateIncrements_closed _ (cycleSideAssignment_closed p)
  have hB := GridEdge.intCoordinateIncrements_boundaryZero _ (cycleSideAssignment_boundary p)
  obtain ⟨hL, hR, hD⟩ := increments.potential_zero_on_border hI
    (fun i hi ↦ Int.cast_eq_zero.mp (hB.left i hi))
    (fun j hj ↦ Int.cast_eq_zero.mp (hB.right j hj))
    (fun i hi ↦ Int.cast_eq_zero.mp (hB.diagonal i hi))
  intro p' hp'
  have hCases : p'.val.1 = 0 ∨ p'.val.1 = p'.val.2 ∨ p'.val.2 = Fin.last n := by
    by_contra! hNot
    exact hp' ⟨hNot.1, lt_of_le_of_ne p'.property hNot.2.1, hNot.2.2⟩
  change increments.potential n p' = 0
  rcases hCases with h | h | h
  · have hp'' : p' = Vertex.left n p'.val.2 := Subtype.ext (Prod.ext h rfl)
    rw [hp'']
    exact hL _
  · have hp'' : p' = Vertex.diagonal n p'.val.2 := Subtype.ext (Prod.ext h rfl)
    rw [hp'']
    exact hD _
  · have hp'' : p' = Vertex.right n p'.val.1 := Subtype.ext (Prod.ext rfl h)
    rw [hp'']
    exact hR _

/-- The actual selected simple cycle has a binary potential. In particular
the span of its values is at most one, independently of any planar winding
number argument. -/
theorem cyclePotential_binary (p : (turnGraph n).Walk w w) (hp : p.IsCycle) :
    (∀ q, cyclePotential p q = 0 ∨ cyclePotential p q = 1) ∨
      (∀ q, cyclePotential p q = 0 ∨ cyclePotential p q = -1) := by
  apply potential_is_binary_of_support_minimal (cyclePotential_zeroBorder p)
  · intro e
    simpa only [signedLabel_cyclePotential] using cycleSideAssignment_unit p hp e
  · intro f hf hne hSub e he
    exact cycleSideAssignment_support_minimal p hp (fun e ↦ e.signedLabel f)
      (fun _ h ↦ signedLabel_boundary_eq_zero_of_zeroBorder hf h)
      (GridEdge.sum_signedLabel_triangleSide_int f) hne
      (by simpa only [signedLabel_cyclePotential] using hSub) e
      (by simpa only [signedLabel_cyclePotential] using he)

end NativeCycle

end QtSelection.LR.Hive.Fulton
