import QtSelection.LR.Hive.Measure.InteriorizedPathGeometry
import QtSelection.LR.Hive.Measure.PathOccurrenceInjections
import QtSelection.LR.Hive.Measure.RadialTransferGuards
import QtSelection.LR.Hive.Measure.RigidRadialEdges

/-!
# Rigidity excludes an interior transfer path with two addition endpoints

Lowering the hive label by the number of visits to each vertex gives a
nonzero boundary-preserving perturbation. Each flat rhombus can charge
its obtuse occurrences to adjacent acute occurrences. The transfers
exclude a collision at an acute occurrence.
-/

namespace QtSelection.LR.Hive.Measure

open Saturation Fulton VertexHalfEdge

variable {n : ℕ}

/-- The adjacent edge of an endpoint is itself the output of two inputs. -/
def IsAdditionEndpoint (w : VertexHalfEdge EdgeOrientation → ℝ) (f : VertexHalfEdge EdgeOrientation) : Prop :=
  ∃ e g, Transfers w e f ∧ Transfers w g f ∧ 0 < w e ∧ 0 < w g ∧ e.1 ≠ g.1

/-- A chain of interior visits with local transfers, including the
half-edge at each end of every step. -/
structure InteriorTransferPath (h : Hive n ℝ) (length : ℕ) where
  position : Fin (length + 2) → Vertex n
  interior (i : Fin (length + 2)) : IsInterior (position i)
  forward : Fin (length + 1) → VertexHalfEdge EdgeOrientation
  backward : Fin (length + 1) → VertexHalfEdge EdgeOrientation
  forward_step (i : Fin (length + 1)) : UnitHalfEdgeStep (position i.castSucc) (position i.succ) (forward i)
  backward_step (i : Fin (length + 1)) : UnitHalfEdgeStep (position i.succ) (position i.castSucc) (backward i)
  forward_pos (i : Fin (length + 1)) :
    0 < (LatticeDensities.fromLabels h.val).vertexHalfEdgeWeight (position i.castSucc) (forward i)
  backward_pos (i : Fin (length + 1)) :
    0 < (LatticeDensities.fromLabels h.val).vertexHalfEdgeWeight (position i.succ) (backward i)
  transfer (i : Fin length) :
    Transfers ((LatticeDensities.fromLabels h.val).vertexHalfEdgeWeight (position i.castSucc.succ))
      (backward i.castSucc) (forward i.succ)
  left_addition : IsAdditionEndpoint ((LatticeDensities.fromLabels h.val).vertexHalfEdgeWeight (position 0)) (forward 0)
  right_addition : IsAdditionEndpoint
    ((LatticeDensities.fromLabels h.val).vertexHalfEdgeWeight (position (Fin.last (length + 1))))
      (backward (Fin.last length))

private theorem radialAdjacent_swap {i j : Fin 6} (h : RadialAdjacent i j) : RadialAdjacent j i := by
  revert i j
  decide

private theorem radialAdjacent_before (k : Fin 6) : RadialAdjacent (k + 2) (k + 1) := by
  fin_cases k <;> decide

private theorem radialAdjacent_after (k : Fin 6) : RadialAdjacent (k + 4) (k + 5) := by
  fin_cases k <;> decide

private theorem not_transfer_self {w : VertexHalfEdge EdgeOrientation → ℝ} (e : VertexHalfEdge EdgeOrientation) :
    ¬ Transfers w e e := by
  rintro (⟨_, h, _⟩ | ⟨h, _⟩) <;> exact h rfl

private theorem not_transfer_between_obtuse_from_acute {w : VertexHalfEdge EdgeOrientation → ℝ}
    {p q s : Vertex n} (r : RhombusIndex n) (hp : IsInterior p)
    (hP : p = (rhombusSharedVertices r).1 ∨ p = (rhombusSharedVertices r).2)
    (hQ : q = (rhombusOppositeVertices r).1 ∨ q = (rhombusOppositeVertices r).2)
    (hS : s = (rhombusSharedVertices r).1 ∨ s = (rhombusSharedVertices r).2)
    {e f : VertexHalfEdge EdgeOrientation} (he : UnitHalfEdgeStep q p e) (hf : UnitHalfEdgeStep q s f) :
    ¬ Transfers w e f := by
  intro hTransfer
  by_cases hEq : p = s
  · subst s
    exact not_transfer_self e ((he.direction_unique hf).symm ▸ hTransfer)
  obtain ⟨H, hH⟩ := UnitHexagon.exists_center_of_isInterior hp
  have hCenter : (rhombusSharedVertices r).1 = H.center ∨ (rhombusSharedVertices r).2 = H.center := by
    rcases hP with hP | hP
    · exact Or.inl (hP.symm.trans hH.symm)
    · exact Or.inr (hP.symm.trans hH.symm)
  obtain ⟨k, rfl⟩ := exists_radial_eq_of_shared_center H r hCenter
  have hOther : s = H.rim k := by
    rcases H.radial_shared_vertices k with hVertices | hVertices <;> rw [hVertices] at hS
    · exact hS.resolve_left (fun he ↦ hEq (hH.symm.trans he.symm))
    · exact hS.resolve_right (fun he ↦ hEq (hH.symm.trans he.symm))
  have hAcute : q = H.rim (k - 1) ∨ q = H.rim (k + 1) := by
    rcases H.radial_opposite_vertices k with h | h <;> rw [h] at hQ
    · exact hQ
    · exact hQ.symm
  rw [← hH] at he
  rw [hOther] at hf
  rcases hAcute with rfl | rfl
  · obtain ⟨ha, hb⟩ := unitSteps_from_radial_acute_before H k
    rw [he.direction_unique ha, hf.direction_unique hb] at hTransfer
    exact not_radialAdjacent_of_transfer hTransfer (radialAdjacent_before k)
  · obtain ⟨ha, hb⟩ := unitSteps_from_radial_acute_after H k
    rw [he.direction_unique ha, hf.direction_unique hb] at hTransfer
    exact not_radialAdjacent_of_transfer hTransfer (radialAdjacent_after k)

namespace InteriorTransferPath

variable {h : Hive n ℝ} {length : ℕ}

private theorem rhombusOccurrenceInjection (P : InteriorTransferPath h length)
    (hPos : h.val ∈ Cone.positiveHiveLabels n) (r : RhombusIndex n) (hr : rhombusSlack r h.val = 0) :
    RhombusOccurrenceInjection P.position r := by
  let source (i : Fin (length + 2)) :=
    P.position i = (rhombusSharedVertices r).1 ∨ P.position i = (rhombusSharedVertices r).2
  let target (i : Fin (length + 2)) :=
    P.position i = (rhombusOppositeVertices r).1 ∨ P.position i = (rhombusOppositeVertices r).2
  change Nonempty ({i // source i} ↪ {i // target i})
  apply nonempty_embedding_of_consecutiveOccurrences source target
  · intro i hi
    obtain ⟨H, hH⟩ := UnitHexagon.exists_center_of_isInterior (P.interior i)
    have hShared : (rhombusSharedVertices r).1 = H.center ∨ (rhombusSharedVertices r).2 = H.center := by
      rcases hi with hi | hi
      · exact Or.inl (hi.symm.trans hH.symm)
      · exact Or.inr (hi.symm.trans hH.symm)
    obtain ⟨k, hk⟩ := exists_radial_eq_of_shared_center H r hShared
    let D := positiveLabelsEquivLatticeMeasures n ⟨h.val, hPos⟩
    let w := D.val.vertexHalfEdgeWeight (P.position i)
    have hZero : w (UnitHexagon.radialHalfEdge k) = 0 := by
      change (LatticeDensities.fromLabels h.val).vertexHalfEdgeWeight (P.position i) _ = 0
      rw [← hH, ← H.radialSlack_eq_halfEdgeWeight, ← hk]
      exact hr
    have hBal := LatticeDensities.vertexHalfEdgeWeight_balanced D.property.1 D.property.2.1 (P.position i)
    have hNonneg := D.vertexHalfEdgeWeight_nonnegative (P.position i)
    have visit {j : Fin (length + 2)} {q : Fin 6} (hj : ConsecutiveOccurrences i j)
        (hStep : UnitHalfEdgeStep (P.position i) (P.position j) (UnitHexagon.radialHalfEdge q))
        (hAdj : RadialAdjacent k q) : ∃ j, ConsecutiveOccurrences i j ∧ target j := by
      rw [← hH] at hStep
      have hRim := rim_eq_of_unitHalfEdgeStep H q hStep
      refine ⟨j, hj, ?_⟩
      change P.position j = _ ∨ P.position j = _
      rw [← hRim, hk]
      rcases H.radial_opposite_vertices k with hOpp | hOpp <;> rw [hOpp]
      · exact (radialAdjacent_swap hAdj).symm.imp (congrArg H.rim) (congrArg H.rim)
      · exact (radialAdjacent_swap hAdj).imp (congrArg H.rim) (congrArg H.rim)
    by_cases hStart : i = 0
    · subst i
      obtain ⟨a, b, ha, hb, haPos, hbPos, hSign⟩ := P.left_addition
      obtain ⟨q, hq⟩ := UnitHexagon.radialHalfEdge_bijective.2 (P.forward 0)
      rw [← hq] at ha hb
      exact visit (j := (0 : Fin (length + 1)).succ) (Or.inl rfl)
        (hq.symm ▸ P.forward_step 0)
        (radial_adjacent_of_zero_of_addition hBal hNonneg ha hb haPos hbPos hSign hZero)
    by_cases hStop : i = Fin.last (length + 1)
    · subst i
      obtain ⟨a, b, ha, hb, haPos, hbPos, hSign⟩ := P.right_addition
      obtain ⟨q, hq⟩ := UnitHexagon.radialHalfEdge_bijective.2 (P.backward (Fin.last length))
      rw [← hq] at ha hb
      exact visit (j := (Fin.last length).castSucc) (Or.inr rfl)
        (hq.symm ▸ P.backward_step (Fin.last length))
        (radial_adjacent_of_zero_of_addition hBal hNonneg ha hb haPos hbPos hSign hZero)
    have hI₀ : i.val ≠ 0 := fun he ↦ hStart (Fin.ext he)
    have hILast : i.val ≠ length + 1 := fun he ↦ hStop (Fin.ext he)
    let j : Fin length := ⟨i.val - 1, by omega⟩
    have hI : i = j.castSucc.succ := Fin.ext (by change i.val = i.val - 1 + 1; omega)
    obtain ⟨a, ha⟩ := UnitHexagon.radialHalfEdge_bijective.2 (P.backward j.castSucc)
    obtain ⟨b, hb⟩ := UnitHexagon.radialHalfEdge_bijective.2 (P.forward j.succ)
    have hA : 0 < w (UnitHexagon.radialHalfEdge a) := by
      change 0 < (LatticeDensities.fromLabels h.val).vertexHalfEdgeWeight (P.position i) _
      rw [ha, hI]
      exact P.backward_pos j.castSucc
    have hB : 0 < w (UnitHexagon.radialHalfEdge b) := by
      change 0 < (LatticeDensities.fromLabels h.val).vertexHalfEdgeWeight (P.position i) _
      rw [hb, hI, Fin.succ_castSucc j]
      exact P.forward_pos j.succ
    have hT : Transfers w (UnitHexagon.radialHalfEdge a) (UnitHexagon.radialHalfEdge b) := by
      change Transfers ((LatticeDensities.fromLabels h.val).vertexHalfEdgeWeight (P.position i)) _ _
      rw [ha, hb, hI]
      exact P.transfer j
    rcases radial_adjacent_of_zero_of_transfer hBal hNonneg hA hB hT hZero with hA' | hB'
    · refine visit (j := j.castSucc.castSucc) (Or.inr ?_) ?_ hA'
      · rw [hI]
        rfl
      · rw [hI, ha]
        exact P.backward_step j.castSucc
    · refine visit (j := j.succ.succ) (Or.inl ?_) ?_ hB'
      · rw [hI]
        rfl
      · rw [hI, Fin.succ_castSucc j, hb]
        exact P.forward_step j.succ
  · intro i j k hij hjk hi hj hk
    let t : Fin length := ⟨i.val, by omega⟩
    have hi' : i = t.castSucc.castSucc := Fin.ext rfl
    have hj' : j = t.castSucc.succ := Fin.ext hij.symm
    have hk' : k = t.succ.succ := Fin.ext (by change k.val = i.val + 1 + 1; omega)
    rw [hi'] at hi
    rw [hj'] at hj
    rw [hk'] at hk
    exact not_transfer_between_obtuse_from_acute r (P.interior _) hi hj hk
      (P.backward_step t.castSucc)
      (by rw [Fin.succ_castSucc t]; exact P.forward_step t.succ) (P.transfer t)

/-- An interior transfer path with addition witnesses at both ends
contradicts uniqueness of the real hive. -/
theorem false_of_subsingleton_fibre (P : InteriorTransferPath h length)
    (hPos : h.val ∈ Cone.positiveHiveLabels n) (hu : Subsingleton (Fibre (boundary h))) : False :=
  not_rhombusOccurrenceInjections_of_subsingleton_fibre hu P.position P.interior
    (P.rhombusOccurrenceInjection hPos)

end InteriorTransferPath

end QtSelection.LR.Hive.Measure
