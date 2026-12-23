import QtSelection.LR.Horn.Spectra.SchubertPieriRowResidualAnalytic
import QtSelection.LR.Horn.Spectra.SchubertRowResidualDerivative
import QtSelection.LR.Horn.Spectra.SchubertPieriPivotGaps

/-!
# The row equations along the horizontal gap directions

With the external frames held fixed, the normalized plane columns
move affinely along the gap directions. Applying the omitted rows
to an incident kernel vector gives the two block derivatives exactly.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p m d a : ℕ}

/-- Upper and lower row readings are exactly the two Schur blocks
evaluated on a vector whose last column is normalized to one. -/
theorem pieriRowCutMatrix_mulVec_appendOne
    (M : Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Unit) ℂ) (u : Fin m → ℂ) :
    M *ᵥ Sum.elim u (fun _ ↦ 1) =
      Sum.elim (M.toBlocks₁₁ *ᵥ u + (M.toBlocks₁₂ · ()))
        (M.toBlocks₂₁ *ᵥ u + (M.toBlocks₂₂ · ())) := by
  funext i
  rcases i with i | i
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

end QtSelection.LR.Horn
