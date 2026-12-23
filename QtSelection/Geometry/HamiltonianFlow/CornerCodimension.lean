import QtSelection.Geometry.HamiltonianFlow.UnionGraphOrientedInduction
import QtSelection.Geometry.Replication.Exponents
import QtSelection.LR.Hive.Measure.Dual.CornerEquality

/-!
# The codimension alternative from the capped boundary face count
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open LR LR.Hive.Measure.Inflation MonomialTangent Replication

variable (T : DiagramTriple)

private theorem cornerCount_pos_of_card_pos {D : YoungDiagram} (hD : 0 < D.card) :
    0 < cornerCount D := by
  rcases Finset.card_pos.mp (show 0 < D.cells.card from hD) with ⟨⟨i, j⟩, hij⟩
  have hi : i < D.colLen 0 :=
    YoungDiagram.mem_iff_lt_colLen.mp (D.up_left_mem le_rfl (Nat.zero_le j) hij)
  rw [cornerCount, Finset.card_pos]
  refine ⟨D.rowLen i, List.mem_toFinset.mpr ?_⟩
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

private theorem finrank_lower_corner (K : Type*) [Field K] :
    Module.finrank K (tangentFamilySector K T.diagram (-1) 0) =
      cornerCount T.left + cornerCount T.right + cornerCount T.output := by
  simpa [hookMultiplicity_zero_zero] using finrank_tangentFamilySector_lower K T.diagram 0 0

private theorem cornerCount_transpose (D : YoungDiagram) :
    cornerCount D.transpose = cornerCount D := by
  rw [← hookMultiplicity_zero_zero, ← hookMultiplicity_zero_zero, hookMultiplicity_transpose]

/-- For nonempty inputs one of the original and transposed orientations
has upper-corner codimension at least two, given the two face bounds. -/
theorem cornerCodim_or_transpose_of_face_bound
    (hL : 0 < T.left.card) (hR : 0 < T.right.card)
    (h : T.output.card = T.left.card + T.right.card)
    (hOne : coefficient T.left T.right T.output = 1)
    (u u' : ℕ)
    (hu : u ≤ Module.finrank ℝ
      (cappedBoundaryDirectionSubmodule T.left.transpose T.right.transpose T.output.transpose))
    (hu' : u' ≤ Module.finrank ℝ (cappedBoundaryDirectionSubmodule T.left T.right T.output)) :
    u + 1 < Module.finrank ℂ (tangentFamilySector ℂ T.diagram (-1) 0) ∨
      u' + 1 < Module.finrank ℂ (tangentFamilySector ℂ (transposedTriple T).diagram (-1) 0) := by
  rw [finrank_lower_corner T ℂ, finrank_lower_corner (transposedTriple T) ℂ]
  simp only [transposedTriple, cornerCount_transpose]
  have hSum := (Nat.add_le_add hu' hu).trans_eq
    (finrank_cappedBoundaryDirections_add_conjugate_eq_cornerCounts hOne)
  have hCl := cornerCount_pos_of_card_pos hL
  have hCr := cornerCount_pos_of_card_pos hR
  have hCo := cornerCount_pos_of_card_pos (show 0 < T.output.card by omega)
  omega

end QtSelection.Geometry.HamiltonianFlow
