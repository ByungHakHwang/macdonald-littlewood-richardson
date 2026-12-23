import QtSelection.LR.Hive.Measure.Dual.BoundaryIncidence
import QtSelection.LR.Hive.Measure.Dual.GridIncidence

/-!
# Indexing boundary rays of the reflected deflation

There is one boundary unit edge in each family for every index in
the side. Reflecting the explicit ray anchors gives the corresponding
primal row lengths as the three outward lattice coordinates.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation

variable {n : ℕ}

/-- The primal boundary edge in one family with a given low coordinate. -/
def boundaryGridEdge (d : EdgeOrientation) (k : Fin n) : BoundaryGridEdge n :=
  ⟨triangleSide (.inl (triangleAtBoundaryEdge d k)) d, by
    have hStep : ¬ n - 1 + 2 ≤ n := by omega
    cases d
    · simp [triangleSide, triangleAtBoundaryEdge, GridEdge.dualRhombus]
    · simp [triangleSide, triangleAtBoundaryEdge, GridEdge.dualRhombus, hStep]
    · simp [triangleSide, triangleAtBoundaryEdge, GridEdge.dualRhombus]⟩

/-- On a boundary edge, recover the low coordinate on that side. -/
def boundaryGridIndex (a : BoundaryGridEdge n) : Fin n :=
  match a.val with
  | .vertical p => p.val.2
  | .horizontal p => p.val.1
  | .diagonal p => p.val.1

@[simp] theorem boundaryGridEdge_orientation (d : EdgeOrientation) (k : Fin n) :
    (boundaryGridEdge d k).val.orientation = d :=
  triangleSide_orientation _ _

@[simp] theorem boundaryGridIndex_boundaryGridEdge (d : EdgeOrientation) (k : Fin n) :
    boundaryGridIndex (boundaryGridEdge d k) = k := by cases d <;> rfl

@[simp] theorem dualSource_boundaryGridEdge (d : EdgeOrientation) (k : Fin n) :
    dualSource (boundaryGridEdge d k).val = .inl (.inl (triangleAtBoundaryEdge d k)) := by
  cases d <;> rfl

theorem boundaryGridEdge_index (a : BoundaryGridEdge n) :
    boundaryGridEdge a.val.orientation (boundaryGridIndex a) = a := by
  apply Subtype.ext
  rcases a with ⟨(⟨⟨j, i⟩, hji⟩ | ⟨⟨j, i⟩, hji⟩ | ⟨⟨j, i⟩, hji⟩), h⟩
  · have hj : j.val = 0 := by
      by_contra hn
      have hp : 0 < j.val := Nat.pos_of_ne_zero hn
      simp [GridEdge.dualRhombus, hp] at h
    exact congrArg GridEdge.vertical (Subtype.ext (Prod.ext (Fin.ext hj.symm) rfl))
  · have hi : i.val = n - 1 := by
      have hp : ¬ i.val + 2 ≤ n := by
        intro hs
        simp [GridEdge.dualRhombus, hs] at h
      omega
    exact congrArg GridEdge.horizontal (Subtype.ext (Prod.ext rfl (Fin.ext hi.symm)))
  · have hj : j.val = i.val := by
      have hn : ¬ j.val < i.val := by
        intro hs
        simp [GridEdge.dualRhombus] at h
        exact (not_le_of_gt hs) h
      exact le_antisymm hji (Nat.le_of_not_gt hn)
    exact congrArg GridEdge.diagonal (Subtype.ext (Prod.ext rfl (Fin.ext hj)))

/-- A canonical enumeration of all boundary grid edges by side and coordinate. -/
def boundaryGridEquiv (n : ℕ) : (EdgeOrientation × Fin n) ≃ BoundaryGridEdge n where
  toFun dk := boundaryGridEdge dk.1 dk.2
  invFun a := (a.val.orientation, boundaryGridIndex a)
  left_inv _dk := Prod.ext (boundaryGridEdge_orientation _ _) (boundaryGridIndex_boundaryGridEdge _ _)
  right_inv := boundaryGridEdge_index

/-- Reflection fixing the top left corner and exchanging the other corners. -/
def reflectChart (size : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (size - p.2, size - p.1)

theorem reflectChart_inTriangle {size : ℝ} {p : ℝ × ℝ} (h : InTriangle size p) :
    InTriangle size (reflectChart size p) := by
  obtain ⟨ha, hb, hc⟩ := h
  exact ⟨sub_nonneg.mpr hc, sub_le_sub_left hb _, sub_le_self _ ha⟩

/-- After reflection, the three outward directions are the native
directions with the horizontal and diagonal families exchanged. -/
def reflectedDirection : EdgeOrientation → EdgeOrientation
  | .vertical => .vertical
  | .horizontal => .diagonal
  | .diagonal => .horizontal

@[simp] theorem reflectedDirection_involutive (d : EdgeOrientation) :
    reflectedDirection (reflectedDirection d) = d := by cases d <;> rfl

/-- The reflected exit coordinate is exactly the row length on the
corresponding side, so multiplicities of equal rows give ray densities. -/
theorem reflectChart_dualBoundaryPoint (f : Vertex n → ℝ) (d : EdgeOrientation) (k : Fin n) :
    reflectChart (outputPart f 1) (dualBoundaryPoint f d k) =
      match d with
      | .vertical => (leftPart f (k.val + 1), outputPart f 1)
      | .horizontal => (0, rightPart f (k.val + 1))
      | .diagonal => (outputPart f (k.val + 1), outputPart f (k.val + 1)) := by
  cases d <;> simp [reflectChart, dualBoundaryPoint]

end QtSelection.LR.Hive.Measure.Inflation
