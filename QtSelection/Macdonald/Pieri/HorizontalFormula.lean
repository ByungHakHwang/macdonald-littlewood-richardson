import QtSelection.Macdonald.Pieri.HorizontalRule
import QtSelection.Macdonald.Pieri.NormalizedCovariance
import QtSelection.Macdonald.Norm.OmegaEvaluation

/-!
# The stable horizontal Macdonald Pieri formula

The actual Macdonald norm and transposition identity give the cell formula
for multiplication by a one-row input.
-/

noncomputable section

namespace QtSelection.Macdonald

private theorem stableStructureCoeff_transpose_hook_ratio (lam mu nu : YoungDiagram) :
    stableStructureCoeff lam mu nu =
      swapQTParameters (stableStructureCoeff lam.transpose mu.transpose nu.transpose) *
        ((diagramLowerProduct nu / diagramUpperProduct nu) /
          (diagramLowerProduct lam / diagramUpperProduct lam)) /
          (diagramLowerProduct mu / diagramUpperProduct mu) :=
  stableStructureCoeff_transpose_hook_ratio_of_norm
    stableMacdonaldPBasis_pairing_self_eq_hookNorm lam mu nu

variable {lam nu : YoungDiagram} {r : ℕ}

/-- For a horizontal strip, the stable monic coefficient of a one-row input is
the product over the cells in the changed columns of the output, divided by the
product over those of the left input and over all cells of the row. -/
theorem stableStructureCoeff_horizontalStrip_eq_pieriProduct
    (hStrip : LR.HorizontalStrip lam nu) (hSize : nu.card = lam.card + r) :
    let T : DiagramTriple := ⟨lam, LR.rowShape r, nu⟩
    stableStructureCoeff T.left T.right T.output = T.selectedCellProduct T.pieriCells :=
  stableStructureCoeff_horizontalStrip_eq_pieriProduct_of_covariance
    stableStructureCoeff_transpose_hook_ratio hStrip hSize

/-- Nonzero stable monic coefficients for a one-row factor occur exactly on the
horizontal strips of the prescribed size. -/
theorem stableStructureCoeff_row_ne_zero_iff :
    stableStructureCoeff lam (LR.rowShape r) nu ≠ 0 ↔
      LR.HorizontalStrip lam nu ∧ nu.card = lam.card + r :=
  stableStructureCoeff_row_ne_zero_iff_of_covariance stableStructureCoeff_transpose_hook_ratio

end QtSelection.Macdonald
