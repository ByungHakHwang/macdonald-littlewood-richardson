import QtSelection.LR.Hive.Measure.Dual.UpperCorner
import QtSelection.LR.Hive.Measure.Dual.TraceSolvability
import QtSelection.LR.Hive.Measure.Dual.NativeConverse
import QtSelection.LR.Hive.Measure.Dual.ActivePlacementLinear

/-!
# Realizing every signed attachment trace assignment

An aligned native line placement restricts to compatible coordinates
for the raw reflected triangles. Integrating those coordinates recovers
an active source direction with the prescribed attachment positions.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone LatticePresentation AttachmentRay

variable {m n : ℕ} {g : Hive m ℝ} {h : Hive n ℝ}

namespace ReflectedBoundaryMatch

variable (B : ReflectedBoundaryMatch g h)

private def sourceRowIndex (r : Role) (i : Fin m) : Fin (n + 1) :=
  ⟨(B.sourceShape r).rowLen i.val, Nat.lt_succ_of_le
    (((B.sourceShape r).rowLen_anti 0 i.val (Nat.zero_le _)).trans (by
      cases r
      · exact B.dualLeftFits
      · exact B.dualRightFits
      · exact B.dualOutputHeight.le))⟩

private theorem sourceRowIndex_ray_pos (r : Role) (i : Fin m) :
    0 < rayRead (LatticeDensities.fromLabels h.val) r (B.sourceRowIndex r i).val := by
  classical
  rw [B.rayRead_eq_count]
  have hm : 0 < paddedRowMultiplicity m (B.sourceShape r) (B.sourceRowIndex r i).val := by
    unfold paddedRowMultiplicity
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  exact_mod_cast hm

private theorem boundary_nativeVertex
    (v : DualNode m → Vertex n) (hv : ∀ a, point (v a) = reflectedDualPoint g.val a)
    (r : Role) (i : Fin m) :
    v (.inr (boundaryGridEdge (sourceSide r) i)) =
      rayVertex (reflectedDirection (sourceSide r)) (B.sourceRowIndex r i) := by
  apply nativePoint_injective
  rw [hv, reflectedDualPoint_boundary]
  have hp := B.rowPart_eq r i.val
  cases r <;> simp only [sourceSide] at hp ⊢
  · change (0, boundaryRowPart g.val .horizontal i.val) = _
    rw [hp]
    simp [point, rayVertex, reflectedDirection, Vertex.left, sourceRowIndex]
  · change (boundaryRowPart g.val .vertical i.val, boundaryRowPart g.val .diagonal 0) = _
    rw [hp, B.base_sideLength]
    rfl
  · change (boundaryRowPart g.val .diagonal i.val, boundaryRowPart g.val .diagonal i.val) = _
    rw [hp]
    rfl

/-- Every assignment satisfying all signed trace equations is realized
by the actual source active direction space. -/
theorem exists_attachmentPositionMap_eq_of_trace (hm : 0 < m)
    (hG : g.val ∈ positiveHiveLabels m) (hH : h.val ∈ positiveHiveLabels n)
    (hOne : coefficient B.lam B.mu B.nu = 1)
    (s : ℝ) (z : ActualAttachment h → ℝ)
    (hTrace : ∀ v : activeKernel (hiveConstraint n) h.val,
      (∑ a, attachmentDirectionMap h v a * z a) = (LatticeDensities.fromLabels v.val).weight n * s) :
    ∃ w : activeKernel (hiveConstraint m) g.val, B.attachmentPositionMap hm w = (s, z) := by
  obtain ⟨x, hEdges, hRays⟩ := exists_native_support_placement_of_trace hH s z hTrace
  let H : positiveHiveLabels n := ⟨h.val, hH⟩
  let D := positiveLabelsEquivLatticeMeasures n H
  have hM : outputPart g.val 1 = (n : ℝ) := B.base_sideLength
  have hSample := reflectedDeflation_sample_eq_hive_of_LR_one hG hM B.base_output_pos
    B.sourceOutputHeight B.sourceLeftFits B.sourceRightFits B.dualRightFits B.dualLeftFits
    B.dualOutputHeight.le hOne B.sourceBoundary H B.dualBoundary
  have hSample' : (reflectedDeflation hG hM B.base_output_pos).sample = D.val := hSample
  have hZ := exists_integer_labels_of_LR_one B.sourceLeftFits B.sourceRightFits
    B.sourceOutputHeight.le hOne g B.sourceBoundary
  obtain ⟨v, hv⟩ := exists_nativeVertex_of_integer_labels hG hM hZ
  let X (t : UnitTriangle m) := x (v (.inl t))
  have hLine := nativePlacement_reflected_edge_line hG hM B.base_output_pos D hSample' v hv x
    (fun e he ↦ hEdges e he.ne')
  have hCompatible : CompatibleDualCoordinates X := by
    intro r
    have he := hLine (GridEdge.ofRhombus r)
    rw [dualTarget_of_interior (GridEdge.dualRhombus_ofRhombus r), dualSource,
      GridEdge.upTriangle_ofRhombus] at he
    exact he
  have hRow (r : Role) (i : Fin m) :
      edgeRead X (boundaryGridEdge (sourceSide r) i).val =
      match r with
      | .left | .right => anchoredCoordinate h z r (B.sourceRowIndex r i)
      | .output => s - anchoredCoordinate h z r (B.sourceRowIndex r i) := by
    let e := boundaryGridEdge (sourceSide r) i
    let k := B.sourceRowIndex r i
    let d := reflectedDirection (sourceSide r)
    have hr : PlanarPresentation.exitArray (LatticeDensities.fromLabels h.val) d k.val ≠ 0 := by
      have hp := (B.sourceRowIndex_ray_pos r i).ne'
      cases r <;> exact hp
    have he := hLine e.val
    rw [dualTarget_of_boundary e, B.boundary_nativeVertex v hv r i,
      show e.val.orientation = sourceSide r from boundaryGridEdge_orientation _ _] at he
    have he' : edgeRead X e.val = lineCoordinate d (x (rayVertex d k)) := by
      change lineCoordinate (reflectedDirection e.val.orientation)
        (x (v (dualSource e.val))) = _
      rw [show e.val.orientation = sourceSide r from boundaryGridEdge_orientation _ _]
      exact he
    rw [he', hRays d k hr]
    cases r <;> simp [d, k, sourceSide, reflectedDirection]
  have hActive : ActiveDualCoordinates g.val X := by
    refine ⟨hCompatible, ?_, ?_, ?_⟩
    · intro r hh
      have hv' : v (.inl (rhombusTriangles r).1) = v (.inl (rhombusTriangles r).2) :=
        nativePoint_injective ((hv _).trans (hh.trans (hv _).symm))
      exact congrArg x hv'
    · intro i hZero
      have hZ' : boundaryRowPart g.val .vertical i.val = 0 := by
        rw [reflectedDualPoint_boundary] at hZero
        exact hZero
      have hz : B.sourceRowIndex .right i = 0 := by
        apply Fin.ext
        have he := (B.rowPart_eq .right i.val).symm.trans hZ'
        exact_mod_cast he
      have hR := hRow .right i
      rw [hz] at hR
      exact hR.trans (anchoredCoordinate_corner h z .right)
    · intro i hZero
      have hZ' : boundaryRowPart g.val .horizontal i.val = 0 := by
        rw [reflectedDualPoint_boundary] at hZero
        exact hZero
      have hz : B.sourceRowIndex .left i = 0 := by
        apply Fin.ext
        have he := (B.rowPart_eq .left i.val).symm.trans hZ'
        exact_mod_cast he
      have hR := hRow .left i
      rw [hz] at hR
      exact hR.trans (anchoredCoordinate_corner h z .left)
  have hMap : X ∈ activeDualPlacementSubmodule g.val :=
    (mem_activeDualPlacementSubmodule_iff (apply_origin g)).mpr hActive
  obtain ⟨w₀, hw₀, hW⟩ := hMap
  let w : activeKernel (hiveConstraint m) g.val := ⟨w₀, hw₀⟩
  have hX : (fun t ↦ reflectedDualPoint w.val (.inl t)) = X := by
    change triangleCoordinateLinear m w₀ = X at hW
    simpa only [funext (triangleCoordinateLinear_apply w₀)] using hW
  have hRows (r : Role) (i : Fin m) :
      boundaryRowPart w.val (sourceSide r) i.val =
      match r with
      | .left | .right => anchoredCoordinate h z r (B.sourceRowIndex r i)
      | .output => s - anchoredCoordinate h z r (B.sourceRowIndex r i) := by
    have he := edgeRead_reflectedDualPoint_boundary w.val (sourceSide r) i
    rw [hX, hRow, reflectedDualPoint_boundary] at he
    cases r <;> simpa [sourceSide, reflectedDirection, lineCoordinate, boundaryRowPart] using he.symm
  have hs : boundaryRowPart w.val .diagonal 0 = s := by
    let i : Fin m := ⟨0, hm⟩
    have hi : B.sourceRowIndex .output i = Fin.last n := Fin.ext B.dualOutputHeight
    have hS := hRows .output i
    rw [hi] at hS
    have hCorner : anchoredCoordinate h z .output (Fin.last n) = 0 :=
      anchoredCoordinate_corner h z .output
    change boundaryRowPart w.val .diagonal 0 = s - anchoredCoordinate h z .output (Fin.last n) at hS
    rwa [hCorner, sub_zero] at hS
  refine ⟨w, Prod.ext ?_ ?_⟩
  · exact (B.attachmentPositionMap_fst hm w).trans hs
  · funext a
    let r := a.val.1
    let i := B.attachmentRow a
    have hRaw : B.sourceRowIndex r i = rawAttachmentIndex a.val := by
      apply Fin.ext
      rw [rawAttachmentIndex_val]
      have he := (B.rowPart_eq r i.val).symm.trans (B.attachmentRow_spec a)
      exact_mod_cast he
    have hA := hRows r i
    rw [hRaw] at hA
    have hz := anchoredCoordinate_attachment h z a
    have he := B.attachmentPositionMap_snd hm w a
    change (B.attachmentPositionMap hm w).2 a = _
    rw [he]
    dsimp only [r, i] at hA
    cases hRole : a.val.1
    all_goals
      simp only [hRole, sourceSide] at hA ⊢
      rw [hRole] at hz
      rw [hz] at hA
    · exact hA
    · exact hA
    · rw [hs, hA]
      ring

end ReflectedBoundaryMatch

end QtSelection.LR.Hive.Measure.Inflation
