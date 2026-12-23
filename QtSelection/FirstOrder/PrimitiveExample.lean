import QtSelection.FirstOrder.RankThreeCompute
import QtSelection.FirstOrder.Stretched

/-!
# Exact first-order values in the primitive example

The triple of this example has two inputs `(5, 4)` and the output `(8, 7, 3)`.
Computing in rank three verifies the unstretched hook-length totals and three
values after doubling the arm lengths. Those three values separate the pairs
of hooks with repeated total length.
-/

namespace QtSelection.FirstOrder

open YoungDiagram

private def primitiveInput (N : ℕ) : YoungDiagram :=
  ofRowLens [5 * N, 4 * N] (by
    have h : 4 * N ≤ 5 * N := by omega
    simpa [List.sortedGE_iff_pairwise] using h)

private def primitiveOutput (N : ℕ) : YoungDiagram :=
  ofRowLens [8 * N, 7 * N, 3 * N] (by
    have h : 7 * N ≤ 8 * N ∧ (3 * N ≤ 8 * N ∧ 3 * N ≤ 7 * N) := by omega
    simpa [List.sortedGE_iff_pairwise, and_assoc] using h)

/-- The unstretched triple with two inputs `(5, 4)` and the output `(8, 7, 3)`. -/
def primitiveExample : DiagramTriple := ⟨primitiveInput 1, primitiveInput 1, primitiveOutput 1⟩

private theorem height_le_length_ofRowLens {w : List ℕ} (h : w.SortedGE) :
    (ofRowLens w h).colLen 0 ≤ w.length := by
  by_contra! hLt
  exact lt_irrefl w.length
    (YoungDiagram.mem_ofRowLens.mp (YoungDiagram.mem_iff_lt_colLen.mpr hLt)).1

private theorem primitiveInputRows (N : ℕ) :
    (fun i : Fin 3 ↦ (primitiveInput N).rowLen i) = ![5 * N, 4 * N, 0] := by
  funext i
  fin_cases i
  · exact YoungDiagram.rowLen_ofRowLens (w := [5 * N, 4 * N]) ⟨0, by simp⟩
  · exact YoungDiagram.rowLen_ofRowLens (w := [5 * N, 4 * N]) ⟨1, by simp⟩
  · exact YoungDiagram.rowLen_eq_zero_iff.mpr (height_le_length_ofRowLens _)

private theorem primitiveOutputRows (N : ℕ) :
    (fun i : Fin 3 ↦ (primitiveOutput N).rowLen i) = ![8 * N, 7 * N, 3 * N] := by
  funext i
  fin_cases i
  · exact YoungDiagram.rowLen_ofRowLens (w := [8 * N, 7 * N, 3 * N]) ⟨0, by simp⟩
  · exact YoungDiagram.rowLen_ofRowLens (w := [8 * N, 7 * N, 3 * N]) ⟨1, by simp⟩
  · exact YoungDiagram.rowLen_ofRowLens (w := [8 * N, 7 * N, 3 * N]) ⟨2, by simp⟩

private theorem primitiveInputHeight (N : ℕ) : (primitiveInput N).colLen 0 ≤ 3 :=
  (height_le_length_ofRowLens _).trans (by decide : 2 ≤ 3)

private theorem primitiveOutputHeight (N : ℕ) : (primitiveOutput N).colLen 0 ≤ 3 :=
  height_le_length_ofRowLens _

/-- The primitive example has three output rows. -/
theorem primitiveExample_height : primitiveExample.output.colLen 0 = 3 := by
  apply le_antisymm (primitiveOutputHeight 1)
  have h := congrFun (primitiveOutputRows 1) (2 : Fin 3)
  have hm : (2, 0) ∈ primitiveExample.output := by
    apply mem_iff_lt_rowLen.mpr
    change primitiveExample.output.rowLen 2 = 3 at h
    rw [h]
    decide
  exact YoungDiagram.lt_colLen_zero_of_mem hm

/-- The original primitive triple is LR-one. -/
theorem primitiveExample_lrCoefficient :
    LR.coefficient primitiveExample.left primitiveExample.right primitiveExample.output = 1 := by
  change LR.coefficient (primitiveInput 1) (primitiveInput 1) (primitiveOutput 1) = 1
  rw [← LR.rankThreeComputeCoefficient_eq _ _ _ (primitiveInputHeight _) (primitiveInputHeight _)
    (primitiveOutputHeight _), LR.rankThreeComputeCoefficient, primitiveInputRows, primitiveOutputRows]
  decide +kernel

/-- The nonzero hook-length totals in the unstretched primitive example. -/
def primitiveExamplePhi : ℕ → ℤ
  | 1 | 8 | 9 => 1
  | 3 | 4 | 6 => -1
  | _ => 0

private theorem primitiveOneCard : (primitiveInput 1).card = 9 ∧ (primitiveOutput 1).card = 18 := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- Exact first-order values on the original diagrams. -/
theorem primitiveExample_unstretchedPhi (r : ℕ) :
    diagramPhi r primitiveExample.left primitiveExample.right primitiveExample.output =
      primitiveExamplePhi r := by
  change diagramPhi r (primitiveInput 1) (primitiveInput 1) (primitiveOutput 1) = _
  by_cases hr : r ≤ 18
  · rw [← computeRankThreePhiRows_eq_diagramPhi r _ _ _ (primitiveInputHeight _)
      (primitiveInputHeight _) (primitiveOutputHeight _) (by rw [primitiveOneCard.1, primitiveOneCard.2]),
      primitiveInputRows, primitiveOutputRows, primitiveOneCard.1]
    interval_cases r <;> decide +kernel
  · have hz : (primitiveOutput 1).card < r := by rw [primitiveOneCard.2]; omega
    rw [diagramPhi_eq_zero_of_gt hz]
    unfold primitiveExamplePhi
    split <;> omega

private theorem primitiveStretchTwo :
    primitiveExample.stretch 2 = ⟨primitiveInput 2, primitiveInput 2, primitiveOutput 2⟩ := by
  have hi : QtSelection.stretch 2 (primitiveInput 1) = primitiveInput 2 := by
    apply YoungDiagram.ext
    change YoungDiagram.cellsOfRowLens ((primitiveInput 1).rowLens.map (2 * ·)) =
      YoungDiagram.cellsOfRowLens [10, 8]
    rw [show (primitiveInput 1).rowLens = [5, 4] from
      YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    rfl
  have ho : QtSelection.stretch 2 (primitiveOutput 1) = primitiveOutput 2 := by
    apply YoungDiagram.ext
    change YoungDiagram.cellsOfRowLens ((primitiveOutput 1).rowLens.map (2 * ·)) =
      YoungDiagram.cellsOfRowLens [16, 14, 6]
    rw [show (primitiveOutput 1).rowLens = [8, 7, 3] from
      YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]
    rfl
  exact congrArg₂ (fun I O ↦ DiagramTriple.mk I I O) hi ho

private theorem primitiveTwoCard : (primitiveInput 2).card = 18 ∧ (primitiveOutput 2).card = 36 := by
  decide +kernel

private theorem primitiveTwiceStretchedPhiRows (r : ℕ) :
    let U := primitiveExample.stretch 2
    diagramPhi r U.left U.right U.output = computeRankThreePhiRows r 18 18 ![10, 8, 0] ![10, 8, 0] ![16, 14, 6] := by
  dsimp only
  rw [primitiveStretchTwo]
  change diagramPhi r (primitiveInput 2) (primitiveInput 2) (primitiveOutput 2) = _
  rw [← computeRankThreePhiRows_eq_diagramPhi r _ _ _ (primitiveInputHeight _)
    (primitiveInputHeight _) (primitiveOutputHeight _) (by rw [primitiveTwoCard.1, primitiveTwoCard.2]),
    primitiveInputRows, primitiveOutputRows, primitiveTwoCard.1]

set_option maxHeartbeats 0 in
/-- Three twice-stretched first-order values separate hooks with equal length. -/
theorem primitiveExample_twiceStretchedPhi :
    let T := primitiveExample.stretch 2
    diagramPhi 4 T.left T.right T.output = 1 ∧
    diagramPhi 8 T.left T.right T.output = -2 ∧
    diagramPhi 13 T.left T.right T.output = 1 := by
  dsimp only
  rw [primitiveTwiceStretchedPhiRows 4, primitiveTwiceStretchedPhiRows 8, primitiveTwiceStretchedPhiRows 13]
  decide +kernel

end QtSelection.FirstOrder
