import QtSelection.LR.Hive.Measure.InteriorizedRigidity
import QtSelection.LR.Hive.Measure.LatticeRootSynthesis
import QtSelection.LR.Hive.Measure.RigidInteriorTransferPath
import QtSelection.LR.Hive.Measure.TransferPathPositions

/-!
# Extremal supports of a rigid output-rank hive

Two distinct witnesses for an addition in one reversible class would
give a transfer path with an addition at each endpoint. After translating
the hive into the interior, lowering the path occurrences contradicts
rigidity. The resulting unique additions give the extremal count.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation Inflation VertexHalfEdge

variable {n : ℕ}

private theorem no_transfersAt_of_addition_endpoint (m : PositiveLatticeMeasure n) {p : Vertex n}
    {i j : DensityIndex n} {f : VertexHalfEdge EdgeOrientation}
    (hf : vertexHalfEdgeIndex p f = some i) (ha : IsAdditionEndpoint (m.val.vertexHalfEdgeWeight p) f) :
    ¬ m.TransfersAt p i j := by
  obtain ⟨e, g, he, hg, hePos, hgPos, hSign⟩ := ha
  intro h
  obtain ⟨_, a, b, hI, _, hTurn⟩ := h
  rw [vertexHalfEdgeIndex_eq_of_same_vertex hI hf] at hTurn
  exact not_transfers_from_addition_target
    (LatticeDensities.vertexHalfEdgeWeight_balanced m.property.1 m.property.2.1 p)
    (m.vertexHalfEdgeWeight_nonnegative p) he hg hSign hePos hgPos hTurn

private theorem impossible_distinct_additionEndpoints {h : Hive n ℝ} (hPos : h.val ∈ Cone.positiveHiveLabels n)
    (g : Hive (n + 3) ℝ) (hg : g.val ∈ Cone.positiveHiveLabels (n + 3))
    (hu : Subsingleton (Fibre (boundary g)))
    (hDensity : LatticeDensities.fromLabels g.val = (LatticeDensities.fromLabels h.val).interiorize n)
    {p q : Vertex n} {i j : DensityIndex n} {e f : VertexHalfEdge EdgeOrientation}
    (hLeft : vertexHalfEdgeIndex p e = some i) (hRight : vertexHalfEdgeIndex q f = some j)
    (ha : IsAdditionEndpoint ((LatticeDensities.fromLabels h.val).vertexHalfEdgeWeight p) e)
    (hb : IsAdditionEndpoint ((LatticeDensities.fromLabels h.val).vertexHalfEdgeWeight q) f)
    (hjPos : 0 < (LatticeDensities.fromLabels h.val).atIndex j)
    (hDistinct : ¬ (p = q ∧ i = j))
    (hReach : let m := positiveLabelsEquivLatticeMeasures n ⟨h.val, hPos⟩
      m.Reaches i j ∧ m.Reaches j i) : False := by
  let m := positiveLabelsEquivLatticeMeasures n ⟨h.val, hPos⟩
  obtain ⟨path, hAlt, hRev⟩ := PositiveLatticeMeasure.TransferPath.exists_alternating_reversible_of_mutual_reaches
    hReach.1 hReach.2
  have hFirst : path.firstVertex ≠ some p := by
    intro hp
    obtain ⟨k, hk⟩ := path.exists_transfersAt_of_firstVertex hp
    exact no_transfersAt_of_addition_endpoint m hLeft ha hk
  have hLast : path.lastVertex ≠ some q := by
    intro hq
    obtain ⟨k, hk⟩ := path.exists_reverse_transfersAt_of_lastVertex hRev hq
    exact no_transfersAt_of_addition_endpoint m hRight hb hk
  have hEmpty : path.length = 0 → p ≠ q := by
    intro hLen hpq
    have hij : i = j := by
      cases path with
      | nil => rfl
      | cons r step tail => simp [PositiveLatticeMeasure.TransferPath.length] at hLen
    exact hDistinct ⟨hpq, hij⟩
  choose a b hNe haIdx hbIdx using fun k : Fin (path.length + 1) ↦
    path.exists_halfEdges_between_positions p q ⟨e, hLeft⟩ ⟨f, hRight⟩ hFirst hLast hEmpty hAlt k
  let pos := path.positions p q
  have hForward (k) : UnitHalfEdgeStep (pos k.castSucc) (pos k.succ) (a k) :=
    (unitHalfEdgeStep_of_shared_index (hNe k) (haIdx k) (hbIdx k)).2
  have hBackward (k) : UnitHalfEdgeStep (pos k.succ) (pos k.castSucc) (b k) :=
    (unitHalfEdgeStep_of_shared_index (Ne.symm (hNe k)) (hbIdx k) (haIdx k)).2
  have hRead (v : Vertex n) (d : VertexHalfEdge EdgeOrientation) :
      (LatticeDensities.fromLabels g.val).vertexHalfEdgeWeight (interiorizeVertex v) d =
        m.val.vertexHalfEdgeWeight v d := by
    rw [hDensity]
    exact LatticeDensities.vertexHalfEdgeWeight_interiorize m.property.1 v d
  have hReadFunction (v : Vertex n) :
      (LatticeDensities.fromLabels g.val).vertexHalfEdgeWeight (interiorizeVertex v) =
        m.val.vertexHalfEdgeWeight v := funext (hRead v)
  have hEdgePos (k : Fin (path.length + 1)) : 0 < m.val.atIndex (path.edgeAt k) := by
    refine Fin.lastCases ?_ (fun t ↦ ?_) k
    · rw [path.edgeAt_last]
      exact hjPos
    · exact (path.transfersAt_internal_position p q t).1
  have hMiddle (k : Fin path.length) :
      Transfers (m.val.vertexHalfEdgeWeight (pos k.castSucc.succ)) (b k.castSucc) (a k.succ) := by
    obtain ⟨_, is, os, hi, ho, ht⟩ := path.transfersAt_internal_position p q k
    have hI := vertexHalfEdgeIndex_eq_of_same_vertex (hbIdx k.castSucc) hi
    have hEq : (k.succ.castSucc : Fin (path.length + 2)) = k.castSucc.succ := Fin.ext rfl
    have ho' := haIdx k.succ
    change vertexHalfEdgeIndex (pos k.succ.castSucc) (a k.succ) = _ at ho'
    rw [hEq] at ho'
    have hO := vertexHalfEdgeIndex_eq_of_same_vertex ho' ho
    rwa [hI, hO]
  have hLeftEnd : IsAdditionEndpoint (m.val.vertexHalfEdgeWeight (pos 0)) (a 0) := by
    have hLeft' := haIdx 0
    simp only [Fin.castSucc_zero, path.positions_zero, path.edgeAt_zero] at hLeft'
    rw [show pos 0 = p from path.positions_zero p q, vertexHalfEdgeIndex_eq_of_same_vertex hLeft' hLeft]
    exact ha
  have hRightEnd : IsAdditionEndpoint (m.val.vertexHalfEdgeWeight (pos (Fin.last (path.length + 1))))
      (b (Fin.last path.length)) := by
    have hRight' := hbIdx (Fin.last path.length)
    simp only [Fin.succ_last, path.positions_last, path.edgeAt_last] at hRight'
    rw [show pos (Fin.last (path.length + 1)) = q from path.positions_last p q,
      vertexHalfEdgeIndex_eq_of_same_vertex hRight' hRight]
    exact hb
  let P : InteriorTransferPath g path.length := {
    position := interiorizeVertex ∘ pos
    interior := fun k ↦ interiorizeVertex_isInterior (pos k)
    forward := a
    backward := b
    forward_step := fun k ↦ (hForward k).interiorize
    backward_step := fun k ↦ (hBackward k).interiorize
    forward_pos := fun k ↦ by
      change 0 < (LatticeDensities.fromLabels g.val).vertexHalfEdgeWeight (interiorizeVertex (pos k.castSucc)) _
      rw [hRead, PositiveLatticeMeasure.halfEdgeWeight_of_index m (haIdx k)]
      exact hEdgePos k
    backward_pos := fun k ↦ by
      change 0 < (LatticeDensities.fromLabels g.val).vertexHalfEdgeWeight (interiorizeVertex (pos k.succ)) _
      rw [hRead, PositiveLatticeMeasure.halfEdgeWeight_of_index m (hbIdx k)]
      exact hEdgePos k
    transfer := fun k ↦ by
      change Transfers ((LatticeDensities.fromLabels g.val).vertexHalfEdgeWeight
        (interiorizeVertex (pos k.castSucc.succ))) _ _
      rw [hReadFunction]
      exact hMiddle k
    left_addition := by
      change IsAdditionEndpoint ((LatticeDensities.fromLabels g.val).vertexHalfEdgeWeight (interiorizeVertex (pos 0))) _
      rw [hReadFunction]
      exact hLeftEnd
    right_addition := by
      change IsAdditionEndpoint ((LatticeDensities.fromLabels g.val).vertexHalfEdgeWeight
        (interiorizeVertex (pos (Fin.last (path.length + 1))))) _
      rw [hReadFunction]
      exact hRightEnd }
  exact P.false_of_subsingleton_fibre hg hu

open QtSelection.LR in
/-- The predecessor classes of each binary addition are intrinsic to its
target class in the canonical measure of an LR-one triple. -/
theorem outputRankLatticeMeasure_hasUniquePredecessorClasses {lam mu nu : YoungDiagram}
    (hOne : coefficient lam mu nu = 1) : (outputRankLatticeMeasure hOne).HasUniquePredecessorClasses := by
  let m := outputRankLatticeMeasure hOne
  have hPos := outputRankHive_positive hOne
  obtain ⟨hLam, hMu⟩ := input_height_le_output_of_coefficient_pos (hOne.symm ▸ Nat.one_pos)
  obtain ⟨g, hg, hu, hD⟩ := exists_interiorizedHive_of_coefficient_eq_one
    hLam hMu le_rfl hOne hPos (outputRankHive_boundary hOne)
  intro x y z x' y' z' hAdd hAdd' hForward hBack
  obtain ⟨hx, hy, _, p, a, b, c, ha, hb, hc, hT, hU, hSign, _⟩ := hAdd
  obtain ⟨hx', hy', hz', q, a', b', c', ha', hb', hc', hT', hU', hSign', _⟩ := hAdd'
  by_cases hSame : p = q ∧ z = z'
  · obtain ⟨rfl, rfl⟩ := hSame
    exact m.predecessor_classes_unique_at_same_vertex p ⟨ha, hb, hc⟩ ⟨ha', hb', hc'⟩
      ⟨hx, hy⟩ ⟨hx', hy'⟩ ⟨hT, hU, hSign⟩ ⟨hT', hU', hSign'⟩
  have hEndpoint : IsAdditionEndpoint (m.val.vertexHalfEdgeWeight p) c :=
    ⟨a, b, hT, hU, (PositiveLatticeMeasure.halfEdgeWeight_of_index m ha).symm ▸ hx, (PositiveLatticeMeasure.halfEdgeWeight_of_index m hb).symm ▸ hy, hSign⟩
  have hEndpoint' : IsAdditionEndpoint (m.val.vertexHalfEdgeWeight q) c' :=
    ⟨a', b', hT', hU', (PositiveLatticeMeasure.halfEdgeWeight_of_index m ha').symm ▸ hx', (PositiveLatticeMeasure.halfEdgeWeight_of_index m hb').symm ▸ hy', hSign'⟩
  exact (impossible_distinct_additionEndpoints hPos g hg hu hD hc hc' hEndpoint hEndpoint'
    (hz'.symm ▸ add_pos hx' hy') hSame ⟨hForward, hBack⟩).elim

/-- The capped LR face dimension equals the number of distinct extremal
supports of the unique output-rank hive. -/
theorem finrank_cappedBoundaryDirections_eq_card_outputRankExtremalSupports
    {lam mu nu : YoungDiagram} (hOne : coefficient lam mu nu = 1) :
    Module.finrank ℝ (cappedBoundaryDirectionSubmodule lam mu nu) =
      Fintype.card (outputRankLatticeMeasure hOne).ExtremalSupportIndex :=
  finrank_cappedBoundaryDirections_eq_card_outputRankExtremalSupports_of_uniquePredecessorClasses
    hOne (outputRankLatticeMeasure_hasUniquePredecessorClasses hOne)

/-- The original and reflected measures have one more extremal component
in total than the original number of attachments. -/
theorem card_outputRankExtremalSupports_add_reflected_eq_attachmentCount_add_one
    {lam mu nu : YoungDiagram} (hOne : coefficient lam mu nu = 1) (hSize : 0 < nu.colLen 0) :
    let hReflected : coefficient mu.transpose lam.transpose nu.transpose = 1 :=
      ((coefficient_transpose mu lam nu).trans (coefficient_comm mu lam nu)).trans hOne
    Fintype.card (outputRankLatticeMeasure hOne).ExtremalSupportIndex +
      Fintype.card (outputRankLatticeMeasure hReflected).ExtremalSupportIndex =
    (outputRankLatticeMeasure hOne).val.attachmentCount (nu.colLen 0) + 1 := by
  intro hReflected
  rw [← finrank_cappedBoundaryDirections_eq_card_outputRankExtremalSupports hOne,
    ← finrank_cappedBoundaryDirections_eq_card_outputRankExtremalSupports hReflected,
    finrank_cappedBoundaryDirections_add_reflected_eq_cornerCounts hOne]
  obtain ⟨hLam, hMu⟩ := input_height_le_output_of_coefficient_pos (hOne.symm ▸ Nat.one_pos)
  exact (attachmentCount_add_one_eq_cornerCounts (outputRankHive_boundary hOne) hLam hMu rfl hSize).symm

end QtSelection.LR.Hive.Measure
