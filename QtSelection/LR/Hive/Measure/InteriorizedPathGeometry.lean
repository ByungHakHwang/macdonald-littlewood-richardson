import QtSelection.LR.Hive.Measure.InteriorizedLatticeMeasure
import QtSelection.LR.Hive.Measure.LatticeHalfEdgeEndpoints
import QtSelection.LR.Hive.Measure.RadialMeasure

/-!
# Unit steps and radial corners of the buffered hive

Translation preserves a native lattice step. At an interior center the
step reaches the rim vertex of its signed direction. The two obtuse
corners, seen from either acute corner, have consecutive radial directions.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation Fulton

variable {n : ℕ}

/-- The same unit step after moving the original vertices into the interior. -/
theorem UnitHalfEdgeStep.interiorize {p q : Vertex n} {e : VertexHalfEdge EdgeOrientation}
    (h : UnitHalfEdgeStep p q e) : UnitHalfEdgeStep (interiorizeVertex p) (interiorizeVertex q) e := by
  rcases e with ⟨s, d⟩
  cases s <;> cases d <;> simp only [UnitHalfEdgeStep, interiorizeVertex, Vertex.chart] at h ⊢ <;> omega

/-- Two signed steps from the same vertex to the same vertex have the same direction. -/
theorem UnitHalfEdgeStep.direction_unique {p q : Vertex n} {e f : VertexHalfEdge EdgeOrientation}
    (he : UnitHalfEdgeStep p q e) (hf : UnitHalfEdgeStep p q f) : e = f := by
  rcases e with ⟨s, d⟩
  rcases f with ⟨t, d'⟩
  cases s <;> cases t <;> cases d <;> cases d' <;> simp only [UnitHalfEdgeStep] at he hf <;>
    first | rfl | omega

theorem rim_eq_of_unitHalfEdgeStep (H : UnitHexagon n) {q : Vertex n} (k : Fin 6)
    (h : UnitHalfEdgeStep H.center q (UnitHexagon.radialHalfEdge k)) : H.rim k = q := by
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  all_goals fin_cases k <;>
    simp [UnitHalfEdgeStep, UnitHexagon.radialHalfEdge, UnitHexagon.center, UnitHexagon.rim,
      Vertex.chart] at h ⊢ <;> omega

theorem unitSteps_from_radial_acute_before (H : UnitHexagon n) (k : Fin 6) :
    UnitHalfEdgeStep (H.rim (k - 1)) H.center (UnitHexagon.radialHalfEdge (k + 2)) ∧
      UnitHalfEdgeStep (H.rim (k - 1)) (H.rim k) (UnitHexagon.radialHalfEdge (k + 1)) := by
  fin_cases k <;> exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem unitSteps_from_radial_acute_after (H : UnitHexagon n) (k : Fin 6) :
    UnitHalfEdgeStep (H.rim (k + 1)) H.center (UnitHexagon.radialHalfEdge (k + 4)) ∧
      UnitHalfEdgeStep (H.rim (k + 1)) (H.rim k) (UnitHexagon.radialHalfEdge (k + 5)) := by
  fin_cases k <;> exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end QtSelection.LR.Hive.Measure
