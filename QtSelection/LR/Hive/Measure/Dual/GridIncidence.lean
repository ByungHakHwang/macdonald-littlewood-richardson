import QtSelection.LR.Hive.Saturation.Flatspace.GridEdges

/-!
# Incidence of dual segments and rays

Each primal unit edge contributes one unit-weight dual segment. Its source
is the incident up triangle. Its target is the opposite down triangle when
the edge is interior, and the boundary ray node when the edge is on the
boundary. This incidence count includes zero-length dual segments.
Identifying their endpoints cancels their flux contributions.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

/-- The boundary edges of the original grid. -/
abbrev BoundaryGridEdge (n : ℕ) := {e : GridEdge n // e.dualRhombus = none}

/-- A prospective deflated vertex or an external ray node. -/
abbrev DualNode (n : ℕ) := UnitTriangle n ⊕ BoundaryGridEdge n

variable {n : ℕ}

/-- The source of the raw dual segment crossing a primal unit edge. -/
def dualSource (e : GridEdge n) : DualNode n := .inl (.inl e.upTriangle)

/-- The other end of the raw segment, using an exit node at a boundary edge. -/
def dualTarget (e : GridEdge n) : DualNode n :=
  if h : e.dualRhombus = none then .inr ⟨e, h⟩
  else .inl (rhombusTriangles (e.dualRhombus.get (Option.isSome_iff_ne_none.mpr h))).2

@[simp] theorem dualTarget_of_interior {e : GridEdge n} {r : RhombusIndex n}
    (h : e.dualRhombus = some r) :
    dualTarget e = .inl (rhombusTriangles r).2 := by
  unfold dualTarget
  split
  · next hn => simp [h] at hn
  · rw [Option.get_of_eq_some _ h]

@[simp] theorem dualTarget_of_boundary (e : BoundaryGridEdge n) :
    dualTarget e.val = .inr e := by
  unfold dualTarget
  rw [dite_eq_left e.property]

theorem dualTarget_ne_up (e : GridEdge n) (p : UpTriangle n) :
    dualTarget e ≠ .inl (.inl p) := by
  cases h : e.dualRhombus with
  | none =>
    rw [dualTarget_of_boundary (⟨e, h⟩ : BoundaryGridEdge n)]
    simp
  | some r =>
    obtain ⟨u, hu⟩ := rhombusTriangles_has_down r
    simp [dualTarget_of_interior h, hu]

theorem dualTarget_eq_down_iff (e : GridEdge n) (p : UpperWindow n) :
    dualTarget e = .inl (.inr p) ↔ e ∈ triangleSides (.inr p) := by
  rw [mem_triangleSides_down_iff]
  cases h : e.dualRhombus with
  | none =>
    rw [dualTarget_of_boundary (⟨e, h⟩ : BoundaryGridEdge n)]
    simp
  | some r => simp [dualTarget_of_interior h]

theorem dualTarget_eq_boundary_iff (e : GridEdge n) (a : BoundaryGridEdge n) :
    dualTarget e = .inr a ↔ e = a.val := by
  constructor
  · intro h
    cases hd : e.dualRhombus with
    | none =>
      rw [dualTarget_of_boundary (⟨e, hd⟩ : BoundaryGridEdge n)] at h
      exact congrArg (fun b : BoundaryGridEdge n ↦ b.val) (Sum.inr.inj h)
    | some r => simp [dualTarget_of_interior hd] at h
  · rintro rfl
    exact dualTarget_of_boundary a

private theorem source_eq_orientation_iff (e : GridEdge n) (p : UpTriangle n)
    (d : EdgeOrientation) :
    e.orientation = d ∧ dualSource e = .inl (.inl p) ↔
      e = triangleSide (.inl p) d := by
  constructor
  · rintro ⟨hDir, hSrc⟩
    have hup : e.upTriangle = p := Sum.inl.inj (Sum.inl.inj hSrc)
    rw [← hDir]
    exact (triangleSide_eq_of_mem_triangleSides ((mem_triangleSides_up_iff e p).mpr hup)).symm
  · rintro rfl
    exact ⟨triangleSide_orientation _ _, by cases d <;> rfl⟩

private theorem target_eq_orientation_iff (e : GridEdge n) (p : UpperWindow n)
    (d : EdgeOrientation) :
    e.orientation = d ∧ dualTarget e = .inl (.inr p) ↔
      e = triangleSide (.inr p) d := by
  constructor
  · rintro ⟨hDir, hTarget⟩
    rw [← hDir]
    exact (triangleSide_eq_of_mem_triangleSides ((dualTarget_eq_down_iff e p).mp hTarget)).symm
  · rintro rfl
    exact ⟨triangleSide_orientation _ _,
      (dualTarget_eq_down_iff _ _).mpr (triangleSide_mem_triangleSides _ _)⟩

/-- There is one outgoing dual ray of unit density at each boundary node.
The direction refers to the corresponding primal edge family. -/
noncomputable def rawDualRay (d : EdgeOrientation) : DualNode n → ℝ
  | .inl _ => 0
  | .inr a => if a.val.orientation = d then 1 else 0

/-- Combinatorial flux prior to identifying coincident points and removing
zero-length segments. Every segment has density one. -/
noncomputable def rawDualFlux (d : EdgeOrientation) (v : DualNode n) : ℝ :=
  open Classical in
  rawDualRay d v + (∑ e : GridEdge n, if e.orientation = d ∧ dualSource e = v then 1 else 0) -
    (∑ e : GridEdge n, if e.orientation = d ∧ dualTarget e = v then 1 else 0)

/-- The raw incidence balances independently of the chosen family.
An up triangle has flux one in each direction, a down triangle flux
minus one and a ray node flux zero. -/
theorem rawDualFlux_eq (d : EdgeOrientation) (v : DualNode n) :
    rawDualFlux d v = match v with
    | .inl (.inl _) => 1
    | .inl (.inr _) => -1
    | .inr _ => 0 := by
  classical
  rcases v with (p | p) | a
  · unfold rawDualFlux
    simp_rw [source_eq_orientation_iff]
    simp [rawDualRay, dualTarget_ne_up]
  · unfold rawDualFlux
    simp_rw [target_eq_orientation_iff]
    simp [rawDualRay, dualSource]
  · unfold rawDualFlux
    have hRay :
        (∑ e : GridEdge n, if e.orientation = d ∧ dualTarget e = .inr a then (1 : ℝ) else 0) =
          rawDualRay d (.inr a) := by
      simp_rw [dualTarget_eq_boundary_iff]
      have h (e : GridEdge n) :
          (e.orientation = d ∧ e = a.val) ↔ e = a.val ∧ a.val.orientation = d := by
        by_cases h : e = a.val <;> simp [h]
      simp_rw [h]
      by_cases hd : a.val.orientation = d <;> simp [hd, rawDualRay]
    rw [hRay]
    simp [dualSource]

end QtSelection.LR.Hive.Measure.Inflation
