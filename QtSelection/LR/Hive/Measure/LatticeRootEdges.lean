import QtSelection.LR.Hive.Measure.FiniteCoordinates
import QtSelection.LR.Hive.Measure.LatticeVertexTransfers

/-!
# Root edges of the native transfer relation

Every supported edge or ray is reachable by local transfers from a root.
A chain preserving density is reversible, since each transfer is
monotone and can be reversed at equal density.
-/

namespace QtSelection.LR.Hive.Measure.PositiveLatticeMeasure

open Saturation

variable {n : ℕ}

/-- A transfer between positive-density edges incident at one vertex. -/
def TransfersTo (m : PositiveLatticeMeasure n) (i j : DensityIndex n) : Prop :=
  0 < m.val.atIndex i ∧
    ∃ (p : Vertex n) (e f : VertexHalfEdge EdgeOrientation),
      vertexHalfEdgeIndex p e = some i ∧ vertexHalfEdgeIndex p f = some j ∧
      VertexHalfEdge.Transfers (m.val.vertexHalfEdgeWeight p) e f

/-- A directed chain of local transfers. -/
abbrev Reaches (m : PositiveLatticeMeasure n) := Relation.ReflTransGen m.TransfersTo

/-- A positive-density edge from which all predecessors can also be reached. -/
def IsRootEdge (m : PositiveLatticeMeasure n) (i : DensityIndex n) : Prop :=
  0 < m.val.atIndex i ∧ ∀ j, m.Reaches j i → m.Reaches i j

theorem halfEdgeWeight_of_index (m : PositiveLatticeMeasure n) {p : Vertex n}
    {e : VertexHalfEdge EdgeOrientation} {i : DensityIndex n}
    (h : vertexHalfEdgeIndex p e = some i) : m.val.vertexHalfEdgeWeight p e = m.val.atIndex i := by
  rw [LatticeDensities.vertexHalfEdgeWeight, h]
  rfl

theorem weight_le_of_transfersTo {m : PositiveLatticeMeasure n} {i j : DensityIndex n}
    (h : m.TransfersTo i j) : m.val.atIndex i ≤ m.val.atIndex j := by
  rcases h with ⟨_, p, e, f, he, hf, h⟩
  have hLe := h.le (LatticeDensities.vertexHalfEdgeWeight_balanced m.property.1 m.property.2.1 p)
    (m.vertexHalfEdgeWeight_nonnegative p)
  rwa [halfEdgeWeight_of_index m he, halfEdgeWeight_of_index m hf] at hLe

theorem reverse_transfersTo_of_eq {m : PositiveLatticeMeasure n} {i j : DensityIndex n}
    (h : m.TransfersTo i j) (hEq : m.val.atIndex i = m.val.atIndex j) : m.TransfersTo j i := by
  rcases h with ⟨hPos, p, e, f, he, hf, h⟩
  refine ⟨hEq ▸ hPos, p, f, e, hf, he, h.reverse_of_eq
    (LatticeDensities.vertexHalfEdgeWeight_balanced m.property.1 m.property.2.1 p) ?_⟩
  rw [halfEdgeWeight_of_index m he, halfEdgeWeight_of_index m hf, hEq]

theorem weight_le_of_reaches {m : PositiveLatticeMeasure n} {i j : DensityIndex n}
    (h : m.Reaches i j) : m.val.atIndex i ≤ m.val.atIndex j := by
  induction h with
  | refl => exact le_rfl
  | tail _ hStep ih => exact ih.trans (weight_le_of_transfersTo hStep)

private theorem weight_pos_of_reaches_to_positive {m : PositiveLatticeMeasure n}
    {i j : DensityIndex n} (h : m.Reaches i j) (hj : 0 < m.val.atIndex j) :
    0 < m.val.atIndex i := by
  induction h with
  | refl => exact hj
  | tail _ hStep ih => exact ih hStep.1

/-- Equal weights at the ends of a transfer chain force each step to be reversible. -/
theorem reverse_reaches_of_eq {m : PositiveLatticeMeasure n} {i j : DensityIndex n}
    (h : m.Reaches i j) (hEq : m.val.atIndex i = m.val.atIndex j) : m.Reaches j i := by
  induction h with
  | refl => exact .refl
  | tail hPath hStep ih =>
    have hStepEq := le_antisymm (weight_le_of_transfersTo hStep)
      (hEq.symm.trans_le (weight_le_of_reaches hPath))
    exact (Relation.ReflTransGen.single (reverse_transfersTo_of_eq hStep hStepEq)).trans
      (ih (hEq.trans hStepEq.symm))

/-- Each positive edge or ray has a root predecessor at minimum density. -/
theorem exists_rootEdge_reaches (m : PositiveLatticeMeasure n) {i : DensityIndex n}
    (hi : 0 < m.val.atIndex i) : ∃ r, m.IsRootEdge r ∧ m.Reaches r i := by
  classical
  let _ := Fintype.ofFinite (DensityIndex n)
  let ancestors := Finset.univ.filter fun j ↦ 0 < m.val.atIndex j ∧ m.Reaches j i
  have hNonempty : ancestors.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, .refl⟩⟩
  obtain ⟨r, hr, hMin⟩ := Finset.exists_min_image ancestors m.val.atIndex hNonempty
  obtain ⟨hPos, hReach⟩ := (Finset.mem_filter.mp hr).2
  refine ⟨r, ⟨hPos, ?_⟩, hReach⟩
  intro j hPath
  have hj := weight_pos_of_reaches_to_positive hPath hPos
  have hjAnc : j ∈ ancestors := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hPath.trans hReach⟩
  exact reverse_reaches_of_eq hPath ((weight_le_of_reaches hPath).antisymm (hMin j hjAnc))

end QtSelection.LR.Hive.Measure.PositiveLatticeMeasure
