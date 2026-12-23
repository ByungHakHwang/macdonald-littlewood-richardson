import QtSelection.LR.Hive.Measure.OutputRankMeasure
import QtSelection.LR.Hive.Measure.RadialMeasure
import QtSelection.LR.Hive.Measure.RigidRadialEdges

/-!
# Missing half-edges at vertices of a rigid hive

Boundary vertices have a missing incident half-edge by the lattice
geometry. At an interior vertex, fibre uniqueness forces a flat radial
rhombus. Its short edge then has density zero.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation Fulton

variable {n : ℕ}

/-- A normalized hive with a singleton real fibre has at least one zero
half-edge reading at every native lattice vertex. -/
theorem exists_zero_halfEdgeWeight_of_subsingleton_fibre {h : Hive n ℝ}
    (hu : Subsingleton (Fibre (boundary h))) (p : Vertex n) :
    ∃ e, (LatticeDensities.fromLabels h.val).vertexHalfEdgeWeight p e = 0 := by
  by_cases hLeft : p.val.1.val = 0
  · exact ⟨(false, .horizontal), by simp [LatticeDensities.vertexHalfEdgeWeight, vertexHalfEdgeIndex, hLeft]⟩
  by_cases hRight : p.val.2.val = n
  · exact ⟨(false, .diagonal), by simp [LatticeDensities.vertexHalfEdgeWeight, vertexHalfEdgeIndex, hRight]⟩
  by_cases hDiagonal : p.val.1.val = p.val.2.val
  · exact ⟨(false, .vertical), by simp [LatticeDensities.vertexHalfEdgeWeight, vertexHalfEdgeIndex, hDiagonal]⟩
  have hp : IsInterior p := ⟨fun he ↦ hLeft (congrArg Fin.val he),
    lt_of_le_of_ne p.property (fun he ↦ hDiagonal (congrArg Fin.val he)),
    fun he ↦ hRight (congrArg Fin.val he)⟩
  obtain ⟨H, rfl⟩ := UnitHexagon.exists_center_of_isInterior hp
  obtain ⟨k, hk⟩ := exists_zero_radialSlack_of_subsingleton_fibre hu H
  exact ⟨UnitHexagon.radialHalfEdge k, (H.radialSlack_eq_halfEdgeWeight h.val k).symm.trans hk⟩

/-- The no-six condition in the coordinates of the canonical output
measure of an LR-one triple. -/
theorem outputRankLatticeMeasure_has_missing_halfEdge {lam mu nu : YoungDiagram}
    (hOne : coefficient lam mu nu = 1) (p : Vertex (nu.colLen 0)) :
    ∃ e, (outputRankLatticeMeasure hOne).val.vertexHalfEdgeWeight p e = 0 := by
  let h := outputRankHive hOne
  have hUnique : Subsingleton (Fibre (boundary h)) := ⟨fun f g ↦ Subtype.ext
    ((outputRankHive_unique hOne (f.property.trans (outputRankHive_boundary hOne))).trans
      (outputRankHive_unique hOne (g.property.trans (outputRankHive_boundary hOne))).symm)⟩
  exact exists_zero_halfEdgeWeight_of_subsingleton_fibre hUnique p

end QtSelection.LR.Hive.Measure
