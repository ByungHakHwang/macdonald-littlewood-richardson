import QtSelection.LR.Hive.Measure.Dual.AttachmentMoments
import QtSelection.LR.Hive.Measure.FaceDirection
import QtSelection.LR.Hive.Measure.TraceCodimension
import QtSelection.LR.Cone.SwapInputs

/-!
# The corner upper bound from the reflected deflation

The explicit attachment map is injective. Its coordinates satisfy the
trace identities for every signed native target direction because the
displaced support preserves each weighted edge's line coordinate.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {m n : ℕ} {g : Hive m ℝ} {h : Hive n ℝ}

namespace ReflectedBoundaryMatch

variable (B : ReflectedBoundaryMatch g h)

theorem attachmentPositionMap_trace
    (hm : 0 < m) (hG : g.val ∈ positiveHiveLabels m) (hH : h.val ∈ positiveHiveLabels n)
    (hOne : coefficient B.lam B.mu B.nu = 1)
    (v : activeKernel (hiveConstraint n) h.val) (w : activeKernel (hiveConstraint m) g.val) :
    (∑ a, attachmentDirectionMap h v a * (B.attachmentPositionMap hm w).2 a) =
      (LatticeDensities.fromLabels v.val).weight n * (B.attachmentPositionMap hm w).1 := by
  let D := LatticeDensities.fromLabels v.val
  let x : Vertex n → ℝ × ℝ := movedPosition w
  have hMoved := D.moved_trace (LatticeDensities.supported_fromLabels v.val)
    (LatticeDensities.balanced_fromLabels v.val) x (boundaryRowPart w.val .diagonal 0)
    (B.movedPosition_edge hG hH hOne w v) (B.movedPosition_boundary hG hH w v)
  have hRow (r : Role) (k : Fin (n + 1)) (i : Fin m)
      (hi : (B.sourceShape r).rowLen i.val = k.val) :
      orientedRayCoordinate x (boundaryRowPart w.val .diagonal 0) r k =
        sourceOrientedRow w.val r i.val := by
    have hP := B.movedPosition_ray_of_row hG w r k i hi
    change x (raySideVertex r k) = _ at hP
    cases r
    · exact congrArg Prod.snd hP
    · exact congrArg Prod.fst hP
    · exact congrArg (fun p : ℝ × ℝ ↦ boundaryRowPart w.val .diagonal 0 - p.1) hP
  rw [B.attachment_moments_eq hm hG hH w v x hRow, B.attachmentPositionMap_fst,
    mul_comm (D.weight n) (boundaryRowPart w.val .diagonal 0)]
  exact hMoved

end ReflectedBoundaryMatch

/-- Exchanging the inputs preserves the dimension of the capped boundary face. -/
theorem finrank_cappedBoundaryDirectionSubmodule_swapInputs (lam mu nu : YoungDiagram) :
    Module.finrank ℝ (cappedBoundaryDirectionSubmodule mu lam nu) =
      Module.finrank ℝ (cappedBoundaryDirectionSubmodule lam mu nu) :=
  finrank_span_twoSidedDirections_capped_shapeBoundary_swapInputs_nativeRank lam mu nu

end QtSelection.LR.Hive.Measure.Inflation
