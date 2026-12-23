import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Long sides and sharp corners

The successive directions of a convex unit-triangle region are `(1,0)`,
`(1,1)`, `(0,1)`, `(-1,0)`, `(-1,-1)`, and `(0,-1)` in the hive chart.
A positive turn across one missing direction gives a sharp corner. Its
two adjacent lengths include a maximal length, by the two balance equations
for the closed boundary.
-/

namespace QtSelection.LR.Hive.Saturation

/-- The side lengths in triangular-lattice order, with zero for a missing side. -/
abbrev SideLengths := Fin 6 → ℕ

namespace SideLengths

/-- The horizontal and vertical displacements around the boundary both vanish. -/
def Closed (w : SideLengths) : Prop :=
  w 0 + w 1 = w 3 + w 4 ∧ w 1 + w 2 = w 4 + w 5

end SideLengths

end QtSelection.LR.Hive.Saturation
