import QtSelection.Macdonald.Pieri.HorizontalCells
import QtSelection.Macdonald.Pieri.VerticalRule

/-!
# The horizontal Pieri formula by Macdonald duality

The normalized transposition formula gives the horizontal Pieri coefficient
from the vertical one.
-/

noncomputable section

namespace QtSelection.Macdonald

variable (hCov : ∀ lam mu nu : YoungDiagram,
    stableStructureCoeff lam mu nu =
      swapQTParameters (stableStructureCoeff lam.transpose mu.transpose nu.transpose) *
        ((diagramLowerProduct nu / diagramUpperProduct nu) /
          (diagramLowerProduct lam / diagramUpperProduct lam)) /
          (diagramLowerProduct mu / diagramUpperProduct mu))

variable {lam nu : YoungDiagram} {r : ℕ}

include hCov

/-- Normalized transposition gives the horizontal coefficient as the product
over the changed columns and the right input. -/
theorem stableStructureCoeff_horizontalStrip_eq_pieriProduct_of_covariance
    (hStrip : LR.HorizontalStrip lam nu) (hSize : nu.card = lam.card + r) :
    let T : DiagramTriple := ⟨lam, LR.rowShape r, nu⟩
    stableStructureCoeff T.left T.right T.output = T.selectedCellProduct T.pieriCells := by
  let T : DiagramTriple := ⟨lam, LR.rowShape r, nu⟩
  have hT : T.InputsContained := ⟨hStrip.1, LR.rowShape_le_of_horizontalStrip hStrip hSize⟩
  have hVert : ∀ i, nu.transpose.rowLen i ≤ lam.transpose.rowLen i + 1 := by
    simpa only [YoungDiagram.rowLen_transpose] using hStrip.2
  have hSize' : nu.transpose.card = lam.transpose.card + r := by
    simpa only [YoungDiagram.card_transpose] using hSize
  change stableStructureCoeff lam (LR.rowShape r) nu = T.selectedCellProduct T.pieriCells
  rw [hCov lam (LR.rowShape r) nu,
    stableStructureCoeff_verticalStrip_eq_cellProduct (YoungDiagram.transpose_mono hStrip.1)
      hVert hSize']
  exact swap_verticalPieriCellProduct_eq_pieriProduct T hT

/-- Normalized transposition also transports the support of the vertical rule. -/
theorem stableStructureCoeff_row_ne_zero_iff_of_covariance :
    stableStructureCoeff lam (LR.rowShape r) nu ≠ 0 ↔
      LR.HorizontalStrip lam nu ∧ nu.card = lam.card + r := by
  have hNorm (D : YoungDiagram) : diagramLowerProduct D / diagramUpperProduct D ≠ 0 :=
    div_ne_zero (diagramLowerProduct_ne_zero D) (diagramUpperProduct_ne_zero D)
  have hSwap (a : QTField) : swapQTParameters a ≠ 0 ↔ a ≠ 0 :=
    map_ne_zero_iff _ swapQTParameters.injective
  rw [hCov]
  have hv : stableStructureCoeff lam.transpose (LR.rowShape r).transpose nu.transpose ≠ 0 ↔
      LR.HorizontalStrip lam nu ∧ nu.card = lam.card + r := by
    simp only [stableStructureCoeff_column_ne_zero_iff, YoungDiagram.card_transpose,
      YoungDiagram.rowLen_transpose, YoungDiagram.transpose_le_iff, LR.HorizontalStrip, and_assoc]
  constructor
  · intro h
    exact hv.mp ((hSwap _).mp (mul_ne_zero_iff.mp (div_ne_zero_iff.mp h).1).1)
  · intro h
    exact div_ne_zero (mul_ne_zero ((hSwap _).mpr (hv.mpr h))
      (div_ne_zero (hNorm nu) (hNorm lam))) (hNorm (LR.rowShape r))

end QtSelection.Macdonald
