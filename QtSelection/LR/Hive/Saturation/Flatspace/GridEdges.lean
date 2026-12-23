import QtSelection.LR.Hive.Saturation.Flatspace

/-!
# The grid edges incident to a small flatspace

Every actual grid edge belongs to exactly one up triangle. For an interior
edge, the rhombus across the edge supplies the other incident triangle.
This gives the underlying side indices for the graph in Buch's proof.
-/

namespace QtSelection.LR.Hive.Saturation

open Cone

variable {n : ℕ}

/-- The three kinds of grid edges. The index of a horizontal edge is the
start of its incident up triangle, one unit below the edge. -/
inductive GridEdge (n : ℕ) where
  | vertical (p : UpTriangle n)
  | horizontal (p : UpTriangle n)
  | diagonal (p : UpTriangle n)
  deriving DecidableEq

namespace GridEdge

private def code : GridEdge n ≃ UpTriangle n ⊕ UpTriangle n ⊕ UpTriangle n where
  toFun
    | .vertical p => .inl p
    | .horizontal p => .inr (.inl p)
    | .diagonal p => .inr (.inr p)
  invFun
    | .inl p => .vertical p
    | .inr (.inl p) => .horizontal p
    | .inr (.inr p) => .diagonal p
  left_inv e := by cases e <;> rfl
  right_inv e := by rcases e with (p | (p | p)) <;> rfl

instance : Fintype (GridEdge n) := Fintype.ofEquiv _ code.symm

/-- The unique incident up triangle of a grid edge. -/
def upTriangle (e : GridEdge n) : UpTriangle n :=
  match e with
  | .vertical p | .horizontal p | .diagonal p => p

/-- The short-edge chart for a native rhombus. -/
def ofRhombus : RhombusIndex n → GridEdge n
  | .inl ⟨⟨j, i⟩, h⟩ => .diagonal ⟨(j, i), h.le⟩
  | .inr (.inl ⟨⟨j, i⟩, h⟩) => by
    have hji : (j : ℕ) < (i : ℕ) := h
    exact .vertical ⟨(⟨j + 1, by omega⟩, i), Nat.succ_le_of_lt hji⟩
  | .inr (.inr ⟨⟨⟨j, i⟩, h⟩, hi⟩) => by
    have hji : (j : ℕ) ≤ (i : ℕ) := h
    have hi' : (i : ℕ) + 2 ≤ n := hi
    exact .horizontal ⟨(⟨j, by omega⟩, ⟨i, by omega⟩), hji⟩

/-- The rhombus across a grid edge, absent precisely on the boundary. -/
def dualRhombus : GridEdge n → Option (RhombusIndex n)
  | .vertical ⟨⟨j, i⟩, h⟩ =>
    if hj : 0 < (j : ℕ) then by
      have hji : (j : ℕ) ≤ (i : ℕ) := h
      exact some (.inr (.inl ⟨(⟨j - 1, by omega⟩, i), by
        change (j : ℕ) - 1 < (i : ℕ)
        omega⟩))
    else none
  | .horizontal ⟨⟨j, i⟩, h⟩ =>
    if hi : (i : ℕ) + 2 ≤ n then by
      have hji : (j : ℕ) ≤ (i : ℕ) := h
      exact some (.inr (.inr ⟨Vertex.chart n j i hji (by omega), hi⟩))
    else none
  | .diagonal ⟨⟨j, i⟩, _⟩ =>
    if hj : j < i then some (.inl ⟨(j, i), hj⟩) else none

@[simp] theorem dualRhombus_ofRhombus (r : RhombusIndex n) : (ofRhombus r).dualRhombus = some r := by
  rcases r with (⟨⟨j, i⟩, h⟩ | (⟨⟨j, i⟩, h⟩ | ⟨⟨⟨j, i⟩, h⟩, hi⟩))
  · simp [dualRhombus, ofRhombus, h]
  · simp [dualRhombus, ofRhombus]
  · have hi' : (i : ℕ) + 2 ≤ n := hi
    simp only [ofRhombus, dualRhombus, hi', dite_true, Option.some.injEq, Sum.inr.injEq]
    exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))

theorem ofRhombus_of_dualRhombus {e : GridEdge n} {r : RhombusIndex n}
    (h : e.dualRhombus = some r) : ofRhombus r = e := by
  rcases e with ⟨⟨j, i⟩, hji⟩ | ⟨⟨j, i⟩, hji⟩ | ⟨⟨j, i⟩, hji⟩
  · simp only [dualRhombus] at h
    split at h
    · next hOK =>
      obtain rfl := Option.some.inj h.symm
      apply congrArg GridEdge.vertical
      apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext
        change (j : ℕ) - 1 + 1 = (j : ℕ)
        omega
      · rfl
    · simp at h
  · simp only [dualRhombus] at h
    split at h
    · obtain rfl := Option.some.inj h.symm
      rfl
    · simp at h
  · simp only [dualRhombus] at h
    split at h
    · obtain rfl := Option.some.inj h.symm
      rfl
    · simp at h

/-- Every rhombus is uniquely determined by its short edge. -/
theorem ofRhombus_injective : Function.Injective (ofRhombus (n := n)) := by
  intro r s h
  exact Option.some.inj (by simpa using congrArg dualRhombus h)

@[simp] theorem dualRhombus_eq_some_iff {e : GridEdge n} {r : RhombusIndex n} :
    e.dualRhombus = some r ↔ ofRhombus r = e := by
  exact ⟨ofRhombus_of_dualRhombus, fun h ↦ h ▸ dualRhombus_ofRhombus r⟩

theorem upTriangle_ofRhombus (r : RhombusIndex n) :
    (.inl (ofRhombus r).upTriangle : UnitTriangle n) = (rhombusTriangles r).1 := by
  rcases r with (⟨⟨j, i⟩, h⟩ | (⟨⟨j, i⟩, h⟩ | ⟨⟨⟨j, i⟩, h⟩, hi⟩)) <;> rfl

end GridEdge

/-- The three sides of an elementary triangle, as actual grid edge indices. -/
def triangleSides : UnitTriangle n → Finset (GridEdge n)
  | .inl p => {.vertical p, .horizontal p, .diagonal p}
  | .inr ⟨⟨j, i⟩, h⟩ => by
    have hji : (j : ℕ) < (i : ℕ) := h
    exact {.vertical ⟨(⟨j + 1, by omega⟩, i), Nat.succ_le_of_lt hji⟩,
      .horizontal ⟨(j, ⟨i - 1, by omega⟩), by
        change (j : ℕ) ≤ (i : ℕ) - 1
        omega⟩, .diagonal ⟨(j, i), h.le⟩}

@[simp] theorem mem_triangleSides_up_iff (e : GridEdge n) (p : UpTriangle n) :
    e ∈ triangleSides (.inl p) ↔ e.upTriangle = p := by
  cases e <;> simp [triangleSides, GridEdge.upTriangle]

theorem shortEdge_mem_triangleSides (r : RhombusIndex n) :
    GridEdge.ofRhombus r ∈ triangleSides (rhombusTriangles r).1 ∧
      GridEdge.ofRhombus r ∈ triangleSides (rhombusTriangles r).2 := by
  constructor
  · rw [← GridEdge.upTriangle_ofRhombus r, mem_triangleSides_up_iff]
  rcases r with (⟨⟨j, i⟩, h⟩ | (⟨⟨j, i⟩, h⟩ | ⟨⟨⟨j, i⟩, h⟩, hi⟩))
  · simp [rhombusTriangles, GridEdge.ofRhombus, triangleSides]
  · simp [rhombusTriangles, GridEdge.ofRhombus, triangleSides]
  · simp [rhombusTriangles, GridEdge.ofRhombus, triangleSides]

theorem mem_triangleSides_down_iff (e : GridEdge n) (p : UpperWindow n) :
    e ∈ triangleSides (.inr p) ↔ ∃ r : RhombusIndex n,
      e.dualRhombus = some r ∧ (rhombusTriangles r).2 = .inr p := by
  constructor
  · rcases p with ⟨⟨j, i⟩, hji⟩
    have hj : (j : ℕ) < (i : ℕ) := hji
    intro he
    simp only [triangleSides, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · let r : RhombusIndex n := .inr (.inl ⟨(j, i), hji⟩)
      exact ⟨r, GridEdge.dualRhombus_ofRhombus r, rfl⟩
    · let a : Vertex n := Vertex.chart n j (i - 1) (by omega) (by omega)
      let r : RhombusIndex n := .inr (.inr ⟨a, by
        change (i : ℕ) - 1 + 2 ≤ n
        omega⟩)
      have hi : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
      refine ⟨r, GridEdge.dualRhombus_ofRhombus r, ?_⟩
      change (Sum.inr (⟨(⟨j, _⟩, ⟨(i : ℕ) - 1 + 1, _⟩), _⟩ : UpperWindow n) : UnitTriangle n) =
        .inr ⟨(j, i), hji⟩
      exact congrArg Sum.inr (Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext hi)))
    · let r : RhombusIndex n := .inl ⟨(j, i), hji⟩
      exact ⟨r, GridEdge.dualRhombus_ofRhombus r, rfl⟩
  · rintro ⟨r, hr, hp⟩
    rw [← hp, ← GridEdge.ofRhombus_of_dualRhombus hr]
    exact (shortEdge_mem_triangleSides r).2

/-- The elementary triangles incident to one side. A boundary edge has
only the up triangle, and an interior edge also has its down triangle. -/
def GridEdge.incidentTriangles (e : GridEdge n) : Finset (UnitTriangle n) :=
  insert (.inl e.upTriangle) ((e.dualRhombus.map (fun r ↦ (rhombusTriangles r).2)).toFinset)

theorem mem_incidentTriangles_iff (e : GridEdge n) (t : UnitTriangle n) :
    t ∈ e.incidentTriangles ↔ e ∈ triangleSides t := by
  cases t with
  | inl p =>
    rw [mem_triangleSides_up_iff]
    unfold GridEdge.incidentTriangles
    cases e.dualRhombus with
    | none => simp [eq_comm]
    | some r =>
      rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hi⟩)) <;>
        simp [rhombusTriangles, eq_comm]
  | inr p =>
    rw [mem_triangleSides_down_iff]
    unfold GridEdge.incidentTriangles
    cases hd : e.dualRhombus with
    | none => simp
    | some r => simp [eq_comm]

/-- The parallel families of elementary edges. -/
inductive EdgeOrientation where
  | vertical | horizontal | diagonal
  deriving DecidableEq

instance : Fintype EdgeOrientation where
  elems := {.vertical, .horizontal, .diagonal}
  complete d := by cases d <;> simp

/-- Read the parallel family of an elementary edge. -/
def GridEdge.orientation : GridEdge n → EdgeOrientation
  | .vertical _ => .vertical
  | .horizontal _ => .horizontal
  | .diagonal _ => .diagonal

/-- Read the unique side of an elementary triangle of one orientation. -/
def triangleSide : UnitTriangle n → EdgeOrientation → GridEdge n
  | .inl p, .vertical => .vertical p
  | .inl p, .horizontal => .horizontal p
  | .inl p, .diagonal => .diagonal p
  | .inr ⟨⟨j, i⟩, h⟩, .vertical => by
    have hji : (j : ℕ) < (i : ℕ) := h
    exact .vertical ⟨(⟨j + 1, by omega⟩, i), Nat.succ_le_of_lt hji⟩
  | .inr ⟨⟨j, i⟩, h⟩, .horizontal => by
    have hji : (j : ℕ) < (i : ℕ) := h
    exact .horizontal ⟨(j, ⟨i - 1, by omega⟩), by
      change (j : ℕ) ≤ (i : ℕ) - 1
      omega⟩
  | .inr ⟨⟨j, i⟩, h⟩, .diagonal => .diagonal ⟨(j, i), h.le⟩

@[simp] theorem triangleSide_orientation (t : UnitTriangle n) (d : EdgeOrientation) :
    (triangleSide t d).orientation = d := by
  rcases t with (p | ⟨⟨j, i⟩, hji⟩) <;> cases d <;> rfl

@[simp] theorem triangleSide_mem_triangleSides (t : UnitTriangle n) (d : EdgeOrientation) :
    triangleSide t d ∈ triangleSides t := by
  rcases t with (p | ⟨⟨j, i⟩, hji⟩) <;> cases d <;> simp [triangleSide, triangleSides]

theorem triangleSide_eq_of_mem_triangleSides {t : UnitTriangle n} {e : GridEdge n}
    (he : e ∈ triangleSides t) : triangleSide t e.orientation = e := by
  rcases t with (p | ⟨⟨j, i⟩, hji⟩) <;>
    simp only [triangleSides, Finset.mem_insert, Finset.mem_singleton] at he
  all_goals
    rcases he with rfl | rfl | rfl <;> rfl

/-- The parallel sides of the two incident triangles coincide exactly in
the orientation of the common short edge. In the other two orientations
these sides are the distinct opposite perimeter edges of the rhombus. -/
theorem triangleSide_eq_iff_short_orientation (r : RhombusIndex n) (d : EdgeOrientation) :
    triangleSide (rhombusTriangles r).1 d = triangleSide (rhombusTriangles r).2 d ↔
      d = (GridEdge.ofRhombus r).orientation := by
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hi⟩)) <;>
    cases d <;> simp only [rhombusTriangles, id_eq, triangleSide, GridEdge.ofRhombus,
      GridEdge.orientation, GridEdge.vertical.injEq, GridEdge.horizontal.injEq, GridEdge.diagonal.injEq,
      Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq, true_and,
      and_true, iff_true, iff_false]
  all_goals first | omega | (have h : (j : ℕ) < (i : ℕ) := hji; omega)

/-- The only edge shared by the two triangles of a rhombus is its short edge. -/
theorem sharedEdge_eq_ofRhombus (r : RhombusIndex n) (e : GridEdge n)
    (hUp : e ∈ triangleSides (rhombusTriangles r).1)
    (hDown : e ∈ triangleSides (rhombusTriangles r).2) :
    e = GridEdge.ofRhombus r := by
  have he := triangleSide_eq_of_mem_triangleSides hUp
  have hd := (triangleSide_eq_iff_short_orientation r e.orientation).mp
    (he.trans (triangleSide_eq_of_mem_triangleSides hDown).symm)
  have hs := triangleSide_eq_of_mem_triangleSides (shortEdge_mem_triangleSides r).1
  rw [hd] at he
  exact he.symm.trans hs

theorem rhombusTriangles_has_up (r : RhombusIndex n) :
    ∃ p : UpTriangle n, (rhombusTriangles r).1 = .inl p :=
  ⟨(GridEdge.ofRhombus r).upTriangle, (GridEdge.upTriangle_ofRhombus r).symm⟩

theorem rhombusTriangles_has_down (r : RhombusIndex n) :
    ∃ p : UpperWindow n, (rhombusTriangles r).2 = .inr p := by
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hi⟩)) <;> exact ⟨_, rfl⟩

theorem incidentTriangles_of_dualRhombus {e : GridEdge n} {r : RhombusIndex n}
    (h : e.dualRhombus = some r) : e.incidentTriangles =
      {(rhombusTriangles r).1, (rhombusTriangles r).2} := by
  have he := GridEdge.ofRhombus_of_dualRhombus h
  rw [← he, GridEdge.incidentTriangles, GridEdge.dualRhombus_ofRhombus,
    GridEdge.upTriangle_ofRhombus]
  rfl

end QtSelection.LR.Hive.Saturation
