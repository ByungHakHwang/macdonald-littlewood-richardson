import QtSelection.Macdonald.Pieri.VerticalCells
import QtSelection.Macdonald.Pieri.VerticalCoefficient

/-!
# The stable vertical Pieri rule in cell form
-/

noncomputable section

namespace QtSelection.Macdonald

open PartitionDivision.Macdonald

variable {lam nu : YoungDiagram} {r : ℕ}

/-- For a vertical skew strip, multiplying by a one-column monic Macdonald
polynomial has the vertical Pieri coefficient expressed in the old cells. -/
theorem stableStructureCoeff_verticalStrip_eq_cellProduct (hle : lam ≤ nu)
    (hvert : ∀ i, nu.rowLen i ≤ lam.rowLen i + 1) (hcard : nu.card = lam.card + r) :
    stableStructureCoeff lam (LR.rowShape r).transpose nu =
      ∏ s ∈ verticalPieriCells lam nu, hookRatio (hook nu s) / hookRatio (hook lam s) := by
  let N := requiredVariables lam (LR.rowShape r).transpose nu
  have hr : r ≤ N := by
    have hm : (LR.rowShape r).transpose.colLen 0 ≤ N :=
      le_max_of_le_right (le_max_left _ _)
    simpa [YoungDiagram.colLen_transpose, LR.rowShape_rowLen] using hm
  have hLa : lam.colLen 0 ≤ N := le_max_left _ _
  have hNu : nu.colLen 0 ≤ N := le_max_of_le_right (le_max_right _ _)
  obtain ⟨δ, hδ, _, hAdd, hCoeff⟩ :=
    stableStructureCoeff_verticalStrip_of_diagram hr hLa hNu hle hvert hcard
  rw [hCoeff, verticalPieriCoefficient_eq_cellProduct hδ, hAdd,
    youngDiagram_partitionVectorOfDiagram lam hLa, youngDiagram_partitionVectorOfDiagram nu hNu]

/-- The nonzero stable vertical coefficients are exactly the coefficients of
skew vertical strips of the prescribed size. -/
theorem stableStructureCoeff_column_ne_zero_iff :
    stableStructureCoeff lam (LR.rowShape r).transpose nu ≠ 0 ↔
      lam ≤ nu ∧ (∀ i, nu.rowLen i ≤ lam.rowLen i + 1) ∧ nu.card = lam.card + r := by
  constructor
  · exact verticalStrip_of_stableStructureCoeff_ne_zero
  · rintro ⟨hle, hvert, hcard⟩
    rw [stableStructureCoeff_verticalStrip_eq_cellProduct hle hvert hcard]
    exact Finset.prod_ne_zero_iff.mpr fun s _ =>
      div_ne_zero (hookRatio_ne_zero _) (hookRatio_ne_zero _)

end QtSelection.Macdonald
