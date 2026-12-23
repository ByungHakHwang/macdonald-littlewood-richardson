import QtSelection.LR.Hive.Saturation.Flatspace.SmallTiles

/-!
# Size of the small flatspace components

The local small-tile criterion is equivalent to requiring at most two
unit triangles in every zero-slack connected component.
-/

open scoped Classical

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ} {f : Vertex n → ℝ}

/-- The finite set of triangles in the connected flatspace of `t`. -/
noncomputable def flatspaceTriangles (f : Vertex n → ℝ) (t : UnitTriangle n) :
    Finset (UnitTriangle n) := Finset.univ.filter (SameFlatspace f t)

@[simp] theorem mem_flatspaceTriangles {t u : UnitTriangle n} :
    u ∈ flatspaceTriangles f t ↔ SameFlatspace f t u := by
  simp [flatspaceTriangles]

end QtSelection.LR.Hive.Saturation
