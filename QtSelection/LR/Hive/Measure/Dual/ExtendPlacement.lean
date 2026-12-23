import QtSelection.LR.Hive.Measure.Dual.NoCrossing
import QtSelection.LR.Hive.Measure.Dual.BoundaryBlocks
import QtSelection.LR.Hive.Measure.Planar.SegmentIncidence

/-!
# Extending deformed node coordinates along the dual support

At a node the new position is determined by the active direction. At a
nonnodal point every covering edge has the same direction. Common
parallel segments have an endpoint incidence, which preserves their
shared line under the deformation.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {n : ℕ} {f g : Vertex n → ℝ}

/-- The base point lies on a positive-length reflected dual edge. -/
def CoveredByDualEdge (f : Vertex n → ℝ) (x : ℝ × ℝ) (e : GridEdge n) : Prop :=
  0 < dualEdgeLength f e ∧
    x ∈ segment ℝ (reflectedDualPoint f (dualSource e)) (reflectedDualPoint f (dualTarget e))

/-- Extend the deformed node positions to the lines of the full support. -/
noncomputable def extendedDualPoint (f g : Vertex n → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  open Classical in
  if hn : ∃ v : DualNode n, reflectedDualPoint f v = x then
    reflectedDualPoint g (Classical.choose hn)
  else if he : ∃ e : GridEdge n, CoveredByDualEdge f x e then
    reflectedDualPoint g (dualSource (Classical.choose he))
  else (0, 0)

theorem extendedDualPoint_eq_of_node (hf : f ∈ positiveHiveLabels n)
    (hg : g ∈ activeKernel (hiveConstraint n) f) (v : DualNode n) :
    extendedDualPoint f g (reflectedDualPoint f v) = reflectedDualPoint g v := by
  classical
  unfold extendedDualPoint
  let hn : ∃ u : DualNode n, reflectedDualPoint f u = reflectedDualPoint f v := ⟨v, rfl⟩
  rw [dite_eq_left hn]
  exact reflectedDualPoint_node_eq_of_activeKernel hf hg _ _ (Classical.choose_spec hn)

private theorem reflectedLine_eq_of_node_mem_segment
    (hf : f ∈ positiveHiveLabels n) (hg : g ∈ activeKernel (hiveConstraint n) f)
    (e : GridEdge n) (v : DualNode n)
    (hv : reflectedDualPoint f v ∈
      segment ℝ (reflectedDualPoint f (dualSource e)) (reflectedDualPoint f (dualTarget e))) :
    lineCoordinate (reflectedDirection e.orientation) (reflectedDualPoint g v) =
      lineCoordinate (reflectedDirection e.orientation) (reflectedDualPoint g (dualSource e)) := by
  obtain ⟨α, β, hα, hβ, hSum, hPos⟩ := hv
  exact reflectedDual_line_eq_of_edge_incidence hf hg e v hα hβ hSum hPos.symm

private theorem same_orientation_of_nonnodal_coverage
    (hf : f ∈ positiveHiveLabels n) {x : ℝ × ℝ}
    (hn : ¬ ∃ v : DualNode n, reflectedDualPoint f v = x)
    (e e' : GridEdge n) (he : CoveredByDualEdge f x e) (he' : CoveredByDualEdge f x e') :
    e.orientation = e'.orientation := by
  by_contra hne
  have hNo (v : DualNode n) : reflectedDualPoint f v ≠ x := fun hv ↦ hn ⟨v, hv⟩
  obtain ⟨α, β, hα, hβ, hSum, hPos⟩ :=
    mem_openSegment_of_ne_left_right (hNo _) (hNo _) he.2
  obtain ⟨γ, δ, hγ, hδ, hSum', hPos'⟩ :=
    mem_openSegment_of_ne_left_right (hNo _) (hNo _) he'.2
  have hEq := reflectedDualPoint_eq_of_strict_crossing hf e e' hne hα hβ hγ hδ hSum hSum'
    (hPos.trans hPos'.symm)
  have hstrict := (reflectedDualPoint_orientedSegment f e he.1).segmentProgress_lt
  rw [hEq] at hstrict
  exact lt_irrefl _ hstrict

private theorem parallel_coverings_line_eq
    (hf : f ∈ positiveHiveLabels n) (hg : g ∈ activeKernel (hiveConstraint n) f)
    {x : ℝ × ℝ} (e e' : GridEdge n) (he : CoveredByDualEdge f x e) (he' : CoveredByDualEdge f x e')
    (hd : e.orientation = e'.orientation) :
    lineCoordinate (reflectedDirection e.orientation) (reflectedDualPoint g (dualSource e)) =
      lineCoordinate (reflectedDirection e.orientation) (reflectedDualPoint g (dualSource e')) := by
  have h := reflectedDualPoint_orientedSegment f e he.1
  have h' := reflectedDualPoint_orientedSegment f e' he'.1
  rw [← hd] at h'
  rcases source_mem_segment_or_source_mem_segment h h' he.2 he'.2 with hS | hS
  · rw [hd]
    exact reflectedLine_eq_of_node_mem_segment hf hg e' (dualSource e) hS
  · exact (reflectedLine_eq_of_node_mem_segment hf hg e (dualSource e') hS).symm

/-- Every position in a positive base segment satisfies that edge's
deformed line equation under the extension. -/
theorem lineCoordinate_extendedDualPoint_eq_of_covered
    (hf : f ∈ positiveHiveLabels n) (hg : g ∈ activeKernel (hiveConstraint n) f)
    {x : ℝ × ℝ} (e : GridEdge n) (he : CoveredByDualEdge f x e) :
    lineCoordinate (reflectedDirection e.orientation) (extendedDualPoint f g x) =
      lineCoordinate (reflectedDirection e.orientation) (reflectedDualPoint g (dualSource e)) := by
  classical
  by_cases hn : ∃ v : DualNode n, reflectedDualPoint f v = x
  · obtain ⟨v, rfl⟩ := hn
    rw [extendedDualPoint_eq_of_node hf hg]
    exact reflectedLine_eq_of_node_mem_segment hf hg e v he.2
  · let hx : ∃ e' : GridEdge n, CoveredByDualEdge f x e' := ⟨e, he⟩
    unfold extendedDualPoint
    rw [dite_eq_right hn, dite_eq_left hx]
    let e' := Classical.choose hx
    have he' : CoveredByDualEdge f x e' := Classical.choose_spec hx
    have hd := same_orientation_of_nonnodal_coverage hf hn e e' he he'
    exact (parallel_coverings_line_eq hf hg e e' he he' hd).symm

end QtSelection.LR.Hive.Measure.Inflation
