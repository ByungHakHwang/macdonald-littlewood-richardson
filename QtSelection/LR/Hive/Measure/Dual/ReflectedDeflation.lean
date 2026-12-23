import QtSelection.LR.Hive.Measure.Dual.GridPlacement
import QtSelection.LR.Hive.Measure.Planar.MergeNodes

/-!
# The balanced reflected deflation of a positive hive

Positive-length dual segments are carried by the primal grid edges.
After the dual vertices are grouped by their geometric positions,
the zero-length edges cancel and raw triangle incidence gives balance.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {n m : ℕ} {f : Vertex n → ℝ}

/-- A primal edge whose dual strip has nonzero length. -/
abbrev PositiveDualEdge (f : Vertex n → ℝ) := {e : GridEdge n // 0 < dualEdgeLength f e}

noncomputable instance positiveDualEdgeFintype (f : Vertex n → ℝ) :
    Fintype (PositiveDualEdge f) := Fintype.ofFinite _

/-- The reflected deflation before merging coincident triangle positions. -/
noncomputable def rawReflectedDeflation (hf : f ∈ positiveHiveLabels n)
    (hM : outputPart f 1 = (m : ℝ))
    (hOutput : ∀ k : Fin n, 0 < outputPart f (k.val + 1)) :
    PlanarPresentation m (DualNode n) (PositiveDualEdge f) where
  point := reflectedDualPoint f
  inside v := hM ▸ reflectedDualPoint_inTriangle hf v
  source e := dualSource e.val
  target e := dualTarget e.val
  direction e := reflectedDirection e.val.orientation
  aligned e := reflectedDualPoint_orientedSegment f e.val e.property
  weight _ := 1
  ray d v := rawDualRay (reflectedDirection d) v
  weight_nonneg _ := zero_le_one
  ray_nonneg d v := by
    cases v
    · exact le_rfl
    · simp only [rawDualRay]
      split_ifs <;> norm_num
  right_anchor v h := by
    rcases v with t | a
    · exact (h rfl).elim
    · obtain ⟨⟨d, k⟩, rfl⟩ := (boundaryGridEquiv n).surjective a
      cases d
      · exact (congrArg Prod.snd (reflectedDualPoint_boundary f .vertical k)).trans hM
      · exact (h (by simp [boundaryGridEquiv, rawDualRay, reflectedDirection])).elim
      · exact (h (by simp [boundaryGridEquiv, rawDualRay, reflectedDirection])).elim
  diagonal_anchor v h := by
    rcases v with t | a
    · exact (h rfl).elim
    · obtain ⟨⟨d, k⟩, rfl⟩ := (boundaryGridEquiv n).surjective a
      cases d
      · exact (h (by simp [boundaryGridEquiv, rawDualRay, reflectedDirection])).elim
      · exact (h (by simp [boundaryGridEquiv, rawDualRay, reflectedDirection])).elim
      · simp [boundaryGridEquiv, reflectedDualPoint, reflectChart_dualBoundaryPoint]
  left_anchor v h := by
    rcases v with t | a
    · exact (h rfl).elim
    · obtain ⟨⟨d, k⟩, rfl⟩ := (boundaryGridEquiv n).surjective a
      cases d
      · exact (h (by simp [boundaryGridEquiv, rawDualRay, reflectedDirection])).elim
      · simp [boundaryGridEquiv, reflectedDualPoint, reflectChart_dualBoundaryPoint]
      · exact (h (by simp [boundaryGridEquiv, rawDualRay, reflectedDirection])).elim
  diagonal_origin v h := by
    rcases v with t | a
    · rfl
    · obtain ⟨⟨d, k⟩, rfl⟩ := (boundaryGridEquiv n).surjective a
      cases d
      · simp [boundaryGridEquiv, rawDualRay, reflectedDirection]
      · simp [boundaryGridEquiv, rawDualRay, reflectedDirection]
      · have hPoint : outputPart f (k.val + 1) = 0 := by
          simpa [boundaryGridEquiv, reflectedDualPoint, reflectChart_dualBoundaryPoint] using h
        exact ((hOutput k).ne' hPoint).elim

private theorem sum_network_endpoint {E : Type*} [Fintype E]
    (dir : E → EdgeOrientation) (site : E → DualNode n) (S : Finset (DualNode n))
    (d : EdgeOrientation) :
    open Classical in
    (∑ v ∈ S, ∑ e, if dir e = d ∧ site e = v then (1 : ℝ) else 0) =
      ∑ e, if dir e = d ∧ site e ∈ S then 1 else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : dir e = d <;> simp [he]

private noncomputable def groupedEdgeFlux (S : Finset (DualNode n))
    (d : EdgeOrientation) (e : GridEdge n) : ℝ :=
  open Classical in
  (if e.orientation = d ∧ dualSource e ∈ S then 1 else 0) -
    (if e.orientation = d ∧ dualTarget e ∈ S then 1 else 0)

private theorem grouped_rawDualFlux (S : Finset (DualNode n)) (d : EdgeOrientation) :
    (∑ v ∈ S, rawDualFlux d v) =
      (∑ v ∈ S, rawDualRay d v) + ∑ e, groupedEdgeFlux S d e := by
  classical
  simp only [rawDualFlux, Finset.sum_sub_distrib, Finset.sum_add_distrib, groupedEdgeFlux,
    sum_network_endpoint]
  abel

private theorem grouped_rawReflectedDeflation (hf : f ∈ positiveHiveLabels n)
    (hM : outputPart f 1 = (m : ℝ))
    (hOutput : ∀ k : Fin n, 0 < outputPart f (k.val + 1))
    (S : Finset (DualNode n)) (d : EdgeOrientation) :
    (∑ v ∈ S, (rawReflectedDeflation hf hM hOutput).flux (reflectedDirection d) v) =
      (∑ v ∈ S, rawDualRay d v) + ∑ e : PositiveDualEdge f, groupedEdgeFlux S d e.val := by
  classical
  simp only [PlanarPresentation.flux, rawReflectedDeflation, reflectedDirection_involutive,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hDir (e : PositiveDualEdge f) : reflectedDirection e.val.orientation = reflectedDirection d ↔
      e.val.orientation = d := by
    constructor
    · intro h
      simpa using congrArg reflectedDirection h
    · exact congrArg reflectedDirection
  simp_rw [hDir, sum_network_endpoint, groupedEdgeFlux, Finset.sum_sub_distrib]
  abel

private theorem groupedFlux_remove_zero (hf : f ∈ positiveHiveLabels n)
    (S : Finset (DualNode n))
    (hS : ∀ v w, reflectedDualPoint f v = reflectedDualPoint f w → (v ∈ S ↔ w ∈ S))
    (d : EdgeOrientation) :
    (∑ e : PositiveDualEdge f, groupedEdgeFlux S d e.val) = ∑ e, groupedEdgeFlux S d e := by
  classical
  have hUniverse : (Finset.univ : Finset (PositiveDualEdge f)) =
      (Finset.univ : Finset (GridEdge n)).subtype (fun e ↦ 0 < dualEdgeLength f e) := by
    ext e
    simp
  rw [hUniverse, Finset.sum_subtype_eq_sum_filter]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e he hNot
  have hz : dualEdgeLength f e = 0 := by
    have hl := dualEdgeLength_nonneg hf e
    by_contra h
    exact hNot (Finset.mem_filter.mpr ⟨he, hl.lt_of_ne' h⟩)
  have hPoint := reflectedDualPoint_eq_of_length_zero f e hz
  have hEq := hS _ _ hPoint
  simp [groupedEdgeFlux, hEq]

/-- After merging coincident points, the reflected deflation is balanced. -/
noncomputable def reflectedDeflation (hf : f ∈ positiveHiveLabels n)
    (hM : outputPart f 1 = (m : ℝ))
    (hOutput : ∀ k : Fin n, 0 < outputPart f (k.val + 1)) :=
  (rawReflectedDeflation hf hM hOutput).mergeNodes

theorem reflectedDeflation_balanced (hf : f ∈ positiveHiveLabels n)
    (hM : outputPart f 1 = (m : ℝ))
    (hOutput : ∀ k : Fin n, 0 < outputPart f (k.val + 1)) :
    (reflectedDeflation hf hM hOutput).Balanced := by
  classical
  let P := rawReflectedDeflation hf hM hOutput
  have hGrouped (w : P.MergedNode) (d : EdgeOrientation) :
      (∑ v ∈ P.mergedFiber w, P.flux (reflectedDirection d) v) =
        ∑ v ∈ P.mergedFiber w, rawDualFlux d v := by
    rw [grouped_rawReflectedDeflation hf hM hOutput,
      groupedFlux_remove_zero hf _ _ d, grouped_rawDualFlux]
    intro v w' hw
    have hPoints : P.point v = P.point w' := hw
    have hNode : P.nodeAt v = P.nodeAt w' := Subtype.ext hPoints
    simp only [PlanarPresentation.mem_mergedFiber, hNode]
  apply P.mergeNodes_balanced_of_grouped
  · intro w
    change (∑ v ∈ P.mergedFiber w, P.flux (reflectedDirection .vertical) v) =
      ∑ v ∈ P.mergedFiber w, P.flux (reflectedDirection .diagonal) v
    rw [hGrouped, hGrouped]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [rawDualFlux_eq, rawDualFlux_eq]
  · intro w
    change (∑ v ∈ P.mergedFiber w, P.flux (reflectedDirection .diagonal) v) =
      ∑ v ∈ P.mergedFiber w, P.flux (reflectedDirection .horizontal) v
    rw [hGrouped, hGrouped]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [rawDualFlux_eq, rawDualFlux_eq]

end QtSelection.LR.Hive.Measure.Inflation
