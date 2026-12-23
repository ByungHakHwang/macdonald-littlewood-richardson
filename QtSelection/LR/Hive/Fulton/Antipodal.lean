import QtSelection.LR.Hive.Saturation.Flatspace

/-!
# Antipodal slack contributions

The signed differences around a rhombus give the four perimeter
throughputs. Nonnegative slack forces the antipodal positive contribution
whenever the support contains a negative contribution. This is the local
antipodal lemma used in the hive-flow proof of multiplicity one.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

/-- The signed differences around the rhombus, starting at one obtuse
corner and going first toward the acute corner of the down triangle. -/
def rhombusPerimeter {R : Type*} [Sub R] (f : Vertex n → R) (r : RhombusIndex n) : Fin 4 → R :=
  let p := (rhombusSharedVertices r).1
  let q := (rhombusSharedVertices r).2
  let u := (rhombusOppositeVertices r).2
  let v := (rhombusOppositeVertices r).1
  ![f u - f p, f q - f u, f v - f q, f p - f v]

/-- The signed difference along the common short edge corresponding to
the first two perimeter steps. -/
def rhombusDiagonal {R : Type*} [Sub R] (f : Vertex n → R) (r : RhombusIndex n) : R :=
  f (rhombusSharedVertices r).2 - f (rhombusSharedVertices r).1

theorem rhombusPerimeter_conservation {R : Type*} [AddCommGroup R]
    (f : Vertex n → R) (r : RhombusIndex n) :
    rhombusPerimeter f r 0 + rhombusPerimeter f r 1 +
      rhombusPerimeter f r 2 + rhombusPerimeter f r 3 = 0 := by
  simp [rhombusPerimeter]

theorem rhombusDiagonal_eq_perimeter {R : Type*} [AddCommGroup R]
    (f : Vertex n → R) (r : RhombusIndex n) :
    rhombusDiagonal f r = rhombusPerimeter f r 0 + rhombusPerimeter f r 1 := by
  simp [rhombusDiagonal, rhombusPerimeter]

/-- A traversal contributing nonzero slack turns around one of the four
corners. A traversal around an obtuse corner uses the shared edge. -/
inductive RhombusCorner where
  | downAcute
  | upAcute
  | firstObtuse
  | secondObtuse

namespace RhombusCorner

/-- Signed support needed to follow the negative contribution at a corner. -/
def negativeSupported {R : Type*} [Zero R] [LT R] [Sub R]
    (f : Vertex n → R) (r : RhombusIndex n) : RhombusCorner → Prop
  | .downAcute => 0 < rhombusPerimeter f r 0 ∧ rhombusPerimeter f r 1 < 0
  | .upAcute => 0 < rhombusPerimeter f r 2 ∧ rhombusPerimeter f r 3 < 0
  | .firstObtuse => 0 < rhombusPerimeter f r 0 ∧ rhombusPerimeter f r 3 < 0 ∧ 0 < rhombusDiagonal f r
  | .secondObtuse => 0 < rhombusPerimeter f r 2 ∧ rhombusPerimeter f r 1 < 0 ∧ rhombusDiagonal f r < 0

/-- Signed support of the contribution obtained by rotating a negative
contribution by half a turn and reversing it. -/
def antipodalSupported {R : Type*} [Zero R] [LT R] [Sub R]
    (f : Vertex n → R) (r : RhombusIndex n) : RhombusCorner → Prop
  | .downAcute => rhombusPerimeter f r 2 < 0 ∧ 0 < rhombusPerimeter f r 3
  | .upAcute => rhombusPerimeter f r 0 < 0 ∧ 0 < rhombusPerimeter f r 1
  | .firstObtuse => rhombusPerimeter f r 2 < 0 ∧ 0 < rhombusPerimeter f r 1 ∧ 0 < rhombusDiagonal f r
  | .secondObtuse => rhombusPerimeter f r 0 < 0 ∧ 0 < rhombusPerimeter f r 3 ∧ rhombusDiagonal f r < 0

end RhombusCorner

end QtSelection.LR.Hive.Fulton
