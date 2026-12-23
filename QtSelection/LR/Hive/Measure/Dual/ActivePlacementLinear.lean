import QtSelection.LR.Hive.Measure.Dual.ActivePlacements
import QtSelection.LR.Hive.Measure.Dual.NodeIncidence
import QtSelection.LR.Hive.Measure.Dual.RecoverLinear

/-!
# The linear space of dual-face placements

Discrete integration identifies the active direction space of a
normalized primal hive with the compatible triangle coordinates that
retain its collapsed interior edges and zero input coordinates.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {n : ℕ}

theorem edgeRead_reflectedDualPoint_boundary (f : Vertex n → ℝ)
    (d : EdgeOrientation) (k : Fin n) :
    edgeRead (fun t ↦ reflectedDualPoint f (.inl t)) (boundaryGridEdge d k).val =
      lineCoordinate (reflectedDirection d) (reflectedDualPoint f (.inr (boundaryGridEdge d k))) := by
  let a := boundaryGridEdge d k
  have hd : a.val.orientation = d := boundaryGridEdge_orientation d k
  have h := dualEdge_endContacts f a.val
  have hLine :
      lineCoordinate (reflectedDirection a.val.orientation) (reflectedDualPoint f (dualSource a.val)) =
        lineCoordinate (reflectedDirection a.val.orientation) (reflectedDualPoint f (dualTarget a.val)) := by
    rw [lineCoordinate_node_eq_edge_difference, lineCoordinate_node_eq_edge_difference,
      h.1.1, h.1.2, h.2.1, h.2.2]
  rw [dualTarget_of_boundary a, hd] at hLine
  change lineCoordinate (reflectedDirection a.val.orientation) (reflectedDualPoint f (dualSource a.val)) =
    lineCoordinate (reflectedDirection d) (reflectedDualPoint f (.inr a))
  rwa [hd]

private theorem edgeRead_reflected_left (f : Vertex n → ℝ) (k : Fin n) :
    edgeRead (fun t ↦ reflectedDualPoint f (.inl t)) (boundaryGridEdge .vertical k).val =
      (reflectedDualPoint f (.inr (boundaryGridEdge .vertical k))).1 :=
  edgeRead_reflectedDualPoint_boundary f .vertical k

private theorem edgeRead_reflected_right (f : Vertex n → ℝ) (k : Fin n) :
    edgeRead (fun t ↦ reflectedDualPoint f (.inl t)) (boundaryGridEdge .horizontal k).val =
      (reflectedDualPoint f (.inr (boundaryGridEdge .horizontal k))).2 := by
  rw [edgeRead_reflectedDualPoint_boundary, reflectedDualPoint_boundary]
  simp [lineCoordinate, reflectedDirection]

/-- The exact homogeneous constraints on dual triangle coordinates along
the active direction space. The two boundary readings are the input
parts of the recovered normalized labelling. -/
def ActiveDualCoordinates (f : Vertex n → ℝ) (x : UnitTriangle n → ℝ × ℝ) : Prop :=
  CompatibleDualCoordinates x ∧
    (∀ r : RhombusIndex n,
      reflectedDualPoint f (.inl (rhombusTriangles r).1) =
        reflectedDualPoint f (.inl (rhombusTriangles r).2) →
      x (rhombusTriangles r).1 = x (rhombusTriangles r).2) ∧
    (∀ i : Fin n, (reflectedDualPoint f (.inr (boundaryGridEdge .vertical i))).1 = 0 →
      edgeRead x (boundaryGridEdge .vertical i).val = 0) ∧
    (∀ i : Fin n, (reflectedDualPoint f (.inr (boundaryGridEdge .horizontal i))).2 = 0 →
      edgeRead x (boundaryGridEdge .horizontal i).val = 0)

private theorem mem_activeKernel_iff_activeDualCoordinates {f g : Vertex n → ℝ}
    (hf : f (Vertex.origin n) = 0) (hg : g (Vertex.origin n) = 0) :
    g ∈ activeKernel (hiveConstraint n) f ↔
      ActiveDualCoordinates f (fun t ↦ reflectedDualPoint g (.inl t)) := by
  rw [mem_activeKernel_iff_reflected_zero_pattern hf]
  simp only [hg, true_and, ActiveDualCoordinates, compatibleDualCoordinates_reflectedDualPoint,
    edgeRead_reflected_left, edgeRead_reflected_right]

/-- The exact image of all primal active directions in dual placements. -/
def activeDualPlacementSubmodule (f : Vertex n → ℝ) :
    Submodule ℝ (UnitTriangle n → ℝ × ℝ) :=
  (activeKernel (hiveConstraint n) f).map (triangleCoordinateLinear n)

theorem mem_activeDualPlacementSubmodule_iff {f : Vertex n → ℝ}
    (hf : f (Vertex.origin n) = 0) {x : UnitTriangle n → ℝ × ℝ} :
    x ∈ activeDualPlacementSubmodule f ↔ ActiveDualCoordinates f x := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    have h0 := ((mem_activeKernel_iff_reflected_zero_pattern hf).mp hg).1
    have hX := (mem_activeKernel_iff_activeDualCoordinates hf h0).mp hg
    have h := funext (triangleCoordinateLinear_apply g)
    rwa [h]
  · intro hx
    let g := recoverLabels x
    have h0 : g (Vertex.origin n) = 0 := recoverLabels_origin x
    have hX : (fun t ↦ reflectedDualPoint g (.inl t)) = x :=
      funext (reflectedDualPoint_recoverLabels hx.1)
    refine ⟨g, (mem_activeKernel_iff_activeDualCoordinates hf h0).mpr (hX.symm ▸ hx), ?_⟩
    exact (funext (triangleCoordinateLinear_apply g)).trans hX

end QtSelection.LR.Hive.Measure.Inflation
