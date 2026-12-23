import QtSelection.LR.Hive.Fulton.Antipodal
import QtSelection.LR.Hive.Fulton.EdgeAssignment

/-!
# Directed support of a balanced circulation

A positive arc of a signed circulation lies on a directed simple cycle.
The proof uses the cut of all vertices reachable from the head of the arc.
This is the signed-flow form of the cycle extraction used by
Bürgisser–Ikenmeyer in their analysis of hive flow differences.

The grid specialization reads the circulation on triangle sides, proves
support-minimal unit extraction, and identifies a local neutral crossing
with signs compatible with the original flow.
-/

namespace QtSelection.LR.Hive.Fulton

open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {F : V → V → ℝ}

section SideAssignments

open Saturation

variable {E P : Type*} [DecidableEq P]

private def outgoingToPort (g : PiecePorts E P) (f : E → ℝ) (e : E) (p : P) : ℝ :=
  (if g.up e = p then f e else 0) - (if g.down e = some p then f e else 0)

/-- Read the antisymmetric circulation on a subdivision graph from its
signed side assignments, with positive direction towards the up port. -/
def fromSideAssignment (g : PiecePorts E P) (f : E → ℝ) : (E ⊕ P) → (E ⊕ P) → ℝ
  | .inl e, .inr p => outgoingToPort g f e p
  | .inr p, .inl e => -outgoingToPort g f e p
  | .inl _, .inl _ | .inr _, .inr _ => 0

theorem fromSideAssignment_skew (g : PiecePorts E P) (f : E → ℝ) (u v : E ⊕ P) :
    fromSideAssignment g f v u = -fromSideAssignment g f u v := by
  rcases u with e | p <;> rcases v with e' | p' <;> simp [fromSideAssignment]

theorem fromSideAssignment_read (g : PiecePorts E P) (f : E → ℝ) (e : E) :
    g.sideFlow (fromSideAssignment g f) e = f e := by
  simp [PiecePorts.sideFlow, fromSideAssignment, outgoingToPort, g.down_ne_up]

variable [Fintype E] [Fintype P]

theorem fromSideAssignment_balance (g : PiecePorts E P) (f : E → ℝ)
    (hBoundary : ∀ e, g.down e = none → f e = 0)
    (hBalance : ∀ p, (∑ e, if g.up e = p then f e else 0) =
      ∑ e, if g.down e = some p then f e else 0) (u : E ⊕ P) :
    ∑ v, fromSideAssignment g f u v = 0 := by
  rcases u with e | p
  · rw [Fintype.sum_sum_type]
    simp only [fromSideAssignment, Finset.sum_const_zero, zero_add, outgoingToPort,
      Finset.sum_sub_distrib]
    cases he : g.down e with
    | none => simp [hBoundary e he]
    | some t => simp
  · rw [Fintype.sum_sum_type]
    simp only [fromSideAssignment, Finset.sum_const_zero, add_zero, outgoingToPort,
      Finset.sum_neg_distrib, Finset.sum_sub_distrib, hBalance p, sub_self, neg_zero]

variable [DecidableEq E]

end SideAssignments

section Grid

open Saturation

variable {n : ℕ}

/-- The subdivided dual graph of all unit triangles. Border sides have a
single triangle port, and interior sides have two. -/
def fullTrianglePorts (n : ℕ) : PiecePorts (GridEdge n) (UnitTriangle n) where
  up e := .inl e.upTriangle
  down e := e.dualRhombus.map fun r ↦ (rhombusTriangles r).2
  down_ne_up := by
    intro e
    cases he : e.dualRhombus with
    | none => simp
    | some r =>
      obtain ⟨q, hq⟩ := rhombusTriangles_has_down r
      simp [hq]

@[simp] theorem fullTrianglePorts_down_none_iff (e : GridEdge n) :
    (fullTrianglePorts n).down e = none ↔ e.dualRhombus = none := by
  simp [fullTrianglePorts]

private theorem fullTrianglePorts_up_eq_iff (e : GridEdge n) (p : UpTriangle n) :
    (fullTrianglePorts n).up e = .inl p ↔ e ∈ triangleSides (.inl p) := by
  simp [fullTrianglePorts]

private theorem fullTrianglePorts_down_eq_iff (e : GridEdge n) (p : Cone.UpperWindow n) :
    (fullTrianglePorts n).down e = some (.inr p) ↔ e ∈ triangleSides (.inr p) := by
  simp [fullTrianglePorts, mem_triangleSides_down_iff, Option.map_eq_some_iff]

private theorem fullTrianglePorts_down_ne_upTriangle (e : GridEdge n) (p : UpTriangle n) :
    (fullTrianglePorts n).down e ≠ some (.inl p) := by
  change e.dualRhombus.map (fun r ↦ (rhombusTriangles r).2) ≠ some (.inl p)
  cases hc : e.dualRhombus with
  | none => simp
  | some r =>
    obtain ⟨q, hq⟩ := rhombusTriangles_has_down r
    simp [hq]

/-- The incoming throughput at a triangle port, measured in its local
orientation. A negative incoming throughput is an exit. -/
def triangleIncoming (f : GridEdge n → ℝ) (t : UnitTriangle n) (d : EdgeOrientation) : ℝ :=
  match t with
  | .inl _ => f (triangleSide t d)
  | .inr _ => -f (triangleSide t d)

theorem triangleIncoming_eq_incidence_flow (f : GridEdge n → ℝ) (t : UnitTriangle n)
    (d : EdgeOrientation) : triangleIncoming f t d =
      fromSideAssignment (fullTrianglePorts n) f (.inl (triangleSide t d)) (.inr t) := by
  rcases t with p | p
  · have hUp := (fullTrianglePorts_up_eq_iff (triangleSide (.inl p) d) p).mpr
      (triangleSide_mem_triangleSides (.inl p) d)
    have hDown := fullTrianglePorts_down_ne_upTriangle (triangleSide (.inl p) d) p
    simp [triangleIncoming, fromSideAssignment, outgoingToPort, hUp, hDown]
  · have hUp : (fullTrianglePorts n).up (triangleSide (.inr p) d) ≠ .inr p := Sum.inl_ne_inr
    have hDown := (fullTrianglePorts_down_eq_iff (triangleSide (.inr p) d) p).mpr
      (triangleSide_mem_triangleSides (.inr p) d)
    simp [triangleIncoming, fromSideAssignment, outgoingToPort, hUp, hDown]

/-- Conservation at a triangle extends a supported entering side to a
supported exit through a different side. This is the local continuation
before any of the rhombus turn restrictions are applied. -/
theorem exists_exiting_triangleSide_of_pos_incoming (f : GridEdge n → ℝ) (t : UnitTriangle n)
    (hClosed : ∑ d : EdgeOrientation, f (triangleSide t d) = 0) (d : EdgeOrientation)
    (hIn : 0 < triangleIncoming f t d) :
    ∃ e : EdgeOrientation, e ≠ d ∧ triangleIncoming f t e < 0 := by
  have hSum : ∑ e : EdgeOrientation, triangleIncoming f t e = 0 := by
    rcases t with p | p
    · exact hClosed
    · simp only [triangleIncoming, Finset.sum_neg_distrib, hClosed, neg_zero]
  by_contra! hNo
  have hAll (e : EdgeOrientation) : 0 ≤ triangleIncoming f t e := by
    by_cases he : e = d
    · simpa only [he] using hIn.le
    · exact hNo e he
  have hPos := Finset.sum_pos' (fun e _ ↦ hAll e) ⟨d, Finset.mem_univ _, hIn⟩
  exact hPos.ne' hSum

/-- A supported exit from a triangle must cross an interior side. In the
neighboring triangle it is a supported entrance and has a next supported
exit. -/
theorem exists_next_supported_turn (f : GridEdge n → ℝ)
    (hBoundary : ∀ e, e.dualRhombus = none → f e = 0)
    (hClosed : ∀ t, ∑ d : EdgeOrientation, f (triangleSide t d) = 0)
    (t : UnitTriangle n) (d : EdgeOrientation) (hExit : triangleIncoming f t d < 0) :
    ∃ (u : UnitTriangle n) (k : EdgeOrientation), u ≠ t ∧ triangleSide u d = triangleSide t d ∧
      0 < triangleIncoming f u d ∧ k ≠ d ∧ triangleIncoming f u k < 0 := by
  let e := triangleSide t d
  have hSide : e ∈ triangleSides t := triangleSide_mem_triangleSides t d
  have hOrient : e.orientation = d := triangleSide_orientation t d
  cases he : e.dualRhombus with
  | none =>
    have hh := hBoundary e he
    cases t
    · change f e < 0 at hExit
      rw [hh] at hExit
      exact (lt_irrefl _ hExit).elim
    · change -f e < 0 at hExit
      rw [hh, neg_zero] at hExit
      exact (lt_irrefl _ hExit).elim
  | some r =>
    have hEdge := GridEdge.ofRhombus_of_dualRhombus he
    have hR : t ∈ e.incidentTriangles := (mem_incidentTriangles_iff e t).mpr hSide
    rw [incidentTriangles_of_dualRhombus he, Finset.mem_insert, Finset.mem_singleton] at hR
    have hUp : triangleSide (rhombusTriangles r).1 d = e := by
      rw [← hOrient]
      exact triangleSide_eq_of_mem_triangleSides (hEdge ▸ (shortEdge_mem_triangleSides r).1)
    have hDown : triangleSide (rhombusTriangles r).2 d = e := by
      rw [← hOrient]
      exact triangleSide_eq_of_mem_triangleSides (hEdge ▸ (shortEdge_mem_triangleSides r).2)
    obtain ⟨p, hp⟩ := rhombusTriangles_has_up r
    obtain ⟨q, hq⟩ := rhombusTriangles_has_down r
    have hDistinct : (rhombusTriangles r).1 ≠ (rhombusTriangles r).2 := by
      rw [hp, hq]
      exact Sum.inl_ne_inr
    have hSigns : triangleIncoming f (rhombusTriangles r).2 d =
        -triangleIncoming f (rhombusTriangles r).1 d := by
      rw [hp, hq]
      simp only [triangleIncoming, ← hp, ← hq, hUp, hDown]
    rcases hR with hT | hT
    · have hEnter : 0 < triangleIncoming f (rhombusTriangles r).2 d := by
        rw [hSigns, ← hT]
        exact neg_pos.mpr hExit
      obtain ⟨k, hk, hNext⟩ := exists_exiting_triangleSide_of_pos_incoming f _ (hClosed _) d hEnter
      exact ⟨_, k, fun h ↦ hDistinct (hT.symm.trans h.symm), hDown, hEnter, hk, hNext⟩
    · have hEnter : 0 < triangleIncoming f (rhombusTriangles r).1 d := by
        rw [hT, hSigns] at hExit
        exact neg_neg_iff_pos.mp hExit
      obtain ⟨k, hk, hNext⟩ := exists_exiting_triangleSide_of_pos_incoming f _ (hClosed _) d hEnter
      exact ⟨_, k, fun h ↦ hDistinct (h.trans hT), hUp, hEnter, hk, hNext⟩

private theorem sum_triangleSides_eq_sum_orientation {A : Type*} [AddCommMonoid A]
    (f : GridEdge n → A) (t : UnitTriangle n) :
    (∑ e ∈ triangleSides t, f e) = ∑ d : EdgeOrientation, f (triangleSide t d) := by
  let a : EdgeOrientation ↪ GridEdge n := ⟨triangleSide t, fun _ _ he ↦ by
    simpa only [triangleSide_orientation] using congrArg GridEdge.orientation he⟩
  have hEq : Finset.univ.map a = triangleSides t := by
    ext e
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, rfl⟩
      exact triangleSide_mem_triangleSides t d
    · intro he
      exact ⟨e.orientation, triangleSide_eq_of_mem_triangleSides he⟩
  rw [← hEq, Finset.sum_map]
  rfl

/-- Balance at the ports of the full triangle graph is the zero sum of
the three signed side assignments of each triangle. -/
theorem fullTrianglePorts_balance_iff {A : Type*} [AddCommMonoid A] (f : GridEdge n → A) :
    (∀ t, (∑ e, if (fullTrianglePorts n).up e = t then f e else 0) =
      ∑ e, if (fullTrianglePorts n).down e = some t then f e else 0) ↔
      ∀ t, (∑ d : EdgeOrientation, f (triangleSide t d)) = 0 := by
  have hFilter (t : UnitTriangle n) : Finset.univ.filter (fun e : GridEdge n ↦ e ∈ triangleSides t) =
      triangleSides t := by ext e; simp
  have hSum (t : UnitTriangle n) : (∑ e, if e ∈ triangleSides t then f e else 0) =
      ∑ d : EdgeOrientation, f (triangleSide t d) := by
    rw [← Finset.sum_filter, hFilter, sum_triangleSides_eq_sum_orientation]
  have hUp (t : UpTriangle n) : ((∑ e, if (fullTrianglePorts n).up e = .inl t then f e else 0) =
      ∑ e, if (fullTrianglePorts n).down e = some (.inl t) then f e else 0) ↔
      (∑ d : EdgeOrientation, f (triangleSide (.inl t) d)) = 0 := by
    simp only [fullTrianglePorts_up_eq_iff, fullTrianglePorts_down_ne_upTriangle, ite_false,
      Finset.sum_const_zero, hSum]
  have hDown (t : Cone.UpperWindow n) : ((∑ e, if (fullTrianglePorts n).up e = .inr t then f e else 0) =
      ∑ e, if (fullTrianglePorts n).down e = some (.inr t) then f e else 0) ↔
      (∑ d : EdgeOrientation, f (triangleSide (.inr t) d)) = 0 := by
    have hNotUp (e : GridEdge n) : (fullTrianglePorts n).up e ≠ .inr t := Sum.inl_ne_inr
    simp only [fullTrianglePorts_down_eq_iff, hNotUp, ite_false, Finset.sum_const_zero, hSum]
    exact eq_comm
  constructor
  · intro h t
    rcases t with t | t
    · exact (hUp t).mp (h (.inl t))
    · exact (hDown t).mp (h (.inr t))
  · intro h t
    rcases t with t | t
    · exact (hUp t).mpr (h (.inl t))
    · exact (hDown t).mpr (h (.inr t))

/-- Vanishing boundary slopes imply zero signed labels on the boundary
edges of the grid. -/
theorem signedLabel_boundary_eq_zero_of_boundaryMap_eq_zero {A : Type*} [AddCommGroup A] {f : Vertex n → A}
    (h : Hive.boundaryMap f = 0)
    {e : GridEdge n} (he : e.dualRhombus = none) : e.signedLabel f = 0 := by
  have hL (i : Fin n) : f (Vertex.left n i.succ) - f (Vertex.left n i.castSucc) = 0 :=
    congrArg (fun b : HiveBoundary n A ↦ b.1 i) h
  have hR (i : Fin n) : f (Vertex.right n i.succ) - f (Vertex.right n i.castSucc) = 0 :=
    congrArg (fun b : HiveBoundary n A ↦ b.2.1 i) h
  have hD (i : Fin n) : f (Vertex.diagonal n i.succ) - f (Vertex.diagonal n i.castSucc) = 0 :=
    congrArg (fun b : HiveBoundary n A ↦ b.2.2 i) h
  rcases e with (⟨⟨j, i⟩, hji⟩ | ⟨⟨j, i⟩, hji⟩ | ⟨⟨j, i⟩, hji⟩)
  · have hj : (j : ℕ) = 0 := by
      by_contra hne
      have hPos := Nat.pos_of_ne_zero hne
      simp [GridEdge.dualRhombus, hPos] at he
    have hj' : j = ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := Fin.ext hj
    subst j
    exact hL i
  · have hi : (i : ℕ) + 1 = n := by
      by_contra hne
      have hGe : (i : ℕ) + 2 ≤ n := by omega
      simp [GridEdge.dualRhombus, hGe] at he
    have hAtRight (x : Fin (n + 1)) (hx : (x : ℕ) ≤ (i : ℕ) + 1) :
        Vertex.chart n x (i + 1) hx (by omega) = Vertex.right n x :=
      Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext hi))
    change f (Vertex.chart n j.succ (i + 1) (by omega) (by omega)) -
      f (Vertex.chart n j.castSucc (i + 1) (by omega) (by omega)) = 0
    rw [hAtRight j.succ (by omega), hAtRight j.castSucc (by omega)]
    exact hR j
  · have hj : j = i := by
      by_contra hne
      have hLt : j < i := lt_of_le_of_ne hji hne
      simp [GridEdge.dualRhombus, hLt] at he
    subst j
    change f (Vertex.diagonal n i.castSucc) - f (Vertex.diagonal n i.succ) = 0
    rw [← neg_sub (f (Vertex.diagonal n i.succ)), hD, neg_zero]

/-- An assignment zero on the border has zero signed label on each of the
three kinds of boundary sides. -/
theorem signedLabel_boundary_eq_zero_of_zeroBorder {A : Type*} [AddCommGroup A]
    {f : Vertex n → A} (hBorder : ∀ p, ¬ IsInterior p → f p = 0)
    {e : GridEdge n} (he : e.dualRhombus = none) : e.signedLabel f = 0 := by
  have hL (i : Fin (n + 1)) : f (Vertex.left n i) = 0 :=
    hBorder _ (by simp [IsInterior, Vertex.left])
  have hR (i : Fin (n + 1)) : f (Vertex.right n i) = 0 :=
    hBorder _ (by simp [IsInterior, Vertex.right])
  have hD (i : Fin (n + 1)) : f (Vertex.diagonal n i) = 0 :=
    hBorder _ (by simp [IsInterior, Vertex.diagonal])
  apply signedLabel_boundary_eq_zero_of_boundaryMap_eq_zero _ he
  ext i <;> simp [Hive.boundaryMap, hL, hR, hD]

/-- The edge differences detect nonzero normalized labels on the grid. -/
theorem exists_nonzero_signedLabel_of_origin_eq_zero {A : Type*} [AddCommGroup A]
    {f : Vertex n → A} (hO : f (Vertex.origin n) = 0) (hf : f ≠ 0) :
    ∃ e : GridEdge n, e.signedLabel f ≠ 0 := by
  by_contra! h
  have hL (i : Fin n) : f (Vertex.left n i.succ) - f (Vertex.left n i.castSucc) = 0 :=
    h (.vertical ⟨(⟨0, Nat.zero_lt_of_lt i.isLt⟩, i), Nat.zero_le _⟩)
  apply hf
  funext p
  apply AddSubgroup.mem_bot.mp
  apply labels_mem_of_left_and_row_differences (⊥ : AddSubgroup A) f
  · exact AddSubgroup.mem_bot.mpr hO
  · exact fun i ↦ AddSubgroup.mem_bot.mpr (hL i)
  · intro j i hji hi
    apply AddSubgroup.mem_bot.mpr
    let t : UpTriangle n := ⟨(⟨j, by omega⟩, ⟨i - 1, by omega⟩), by
      change j ≤ i - 1
      omega⟩
    have hZero := h (.horizontal t)
    have hVertex (k : ℕ) (hk : k ≤ i) :
        Vertex.chart n k (i - 1 + 1) (by omega) (by omega) = Vertex.chart n k i hk hi := by
      apply Subtype.ext
      apply Prod.ext <;> apply Fin.ext
      · rfl
      · change i - 1 + 1 = i
        omega
    change f (Vertex.chart n (j + 1) (i - 1 + 1) (by omega) (by omega)) -
      f (Vertex.chart n j (i - 1 + 1) (by omega) (by omega)) = 0 at hZero
    rwa [hVertex (j + 1) (Nat.succ_le_of_lt hji), hVertex j hji.le] at hZero

end Grid

namespace RhombusCorner

open Saturation

variable {n : ℕ}

/-- The perimeter side with positive throughput in the negative turn at
this corner. The sign convention is the one of `rhombusPerimeter`. -/
def entrySide : RhombusCorner → Fin 4
  | .downAcute | .firstObtuse => 0
  | .upAcute | .secondObtuse => 2

end RhombusCorner

end QtSelection.LR.Hive.Fulton
