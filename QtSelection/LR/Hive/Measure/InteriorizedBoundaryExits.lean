import QtSelection.LR.Hive.Measure.InteriorizedBoundary
import QtSelection.LR.Hive.Measure.Attachments

/-!
# Exit densities of the interiorized boundary
-/

namespace QtSelection.LR.Hive.Measure

variable {n : ℕ}

/-- Prepending full rows shifts the two input exit families by one
and the output exit family by two. This includes the corner exits. -/
theorem exits_fromLabels_of_interiorizedBoundary {lam mu nu : YoungDiagram}
    (hLam : lam.colLen 0 ≤ n) (hMu : mu.colLen 0 ≤ n) (hNu : nu.colLen 0 ≤ n)
    (hOne : coefficient lam mu nu = 1)
    {f : Vertex n → ℝ} {g : Vertex (n+3) → ℝ}
    (hf : boundaryMap f = realBoundary (shapeBoundary n lam mu nu))
    (hg : boundaryMap g = realBoundary (shapeBoundary (n+3)
      (prependFullRows (nu.rowLen 0) 1 lam) (prependFullRows (nu.rowLen 0) 1 mu)
      (prependFullRows (nu.rowLen 0) 2 nu))) :
    (LatticeDensities.fromLabels g).exits =
      (fun i ↦ if 1 ≤ i then leftRay f (i-1) else 0,
        fun i ↦ if 1 ≤ i then rightRay f (i-1) else 0,
        fun i ↦ if 2 ≤ i then diagonalRay f (i-2) else 0) := by
  let M := nu.rowLen 0
  have hPos : 0 < coefficient lam.transpose mu.transpose nu.transpose := by
    rw [coefficient_transpose,hOne]
    exact Nat.one_pos
  obtain ⟨hL,hR⟩ := input_height_le_output_of_coefficient_pos hPos
  rw [YoungDiagram.colLen_transpose,YoungDiagram.colLen_transpose] at hL hR
  have hL' : (prependFullRows M 1 lam).colLen 0 ≤ n+3 := (height_prependFullRows_le _ _ _).trans (by omega)
  have hR' : (prependFullRows M 1 mu).colLen 0 ≤ n+3 := (height_prependFullRows_le _ _ _).trans (by omega)
  have hC' : (prependFullRows M 2 nu).colLen 0 ≤ n+3 := (height_prependFullRows_le _ _ _).trans (by omega)
  have hLeft (i : ℕ) : leftPart g (i+1) = (if i < 1 then M else lam.rowLen (i-1) : ℕ) := by
    rw [leftPart_succ_eq_rowLen hg hL',rowLen_prependFullRows _ _ _ hL]
  have hRight (i : ℕ) : rightPart g (i+1) = (if i < 1 then M else mu.rowLen (i-1) : ℕ) := by
    rw [rightPart_succ_eq_rowLen hg hR',rowLen_prependFullRows _ _ _ hR]
  have hOut (i : ℕ) : outputPart g (i+1) = (if i < 2 then M else nu.rowLen (i-2) : ℕ) := by
    rw [outputPart_succ_eq_rowLen hg hC',rowLen_prependFullRows _ _ _ le_rfl]
  ext i
  · change leftRay g i = if 1 ≤ i then leftRay f (i-1) else 0
    rcases i with (_ | _ | i) <;>
      simp (disch := omega) [leftRay,hLeft,hOut,leftPart_succ_eq_rowLen hf hLam,
        outputPart_succ_eq_rowLen hf hNu,M]
  · change rightRay g i = if 1 ≤ i then rightRay f (i-1) else 0
    rcases i with (_ | _ | i) <;>
      simp (disch := omega) [rightRay,hRight,hOut,rightPart_succ_eq_rowLen hf hMu,
        outputPart_succ_eq_rowLen hf hNu,M]
  · change diagonalRay g i = if 2 ≤ i then diagonalRay f (i-2) else 0
    rcases i with (_ | _ | _ | i) <;>
      simp (disch := omega) [diagonalRay,hOut,outputPart_succ_eq_rowLen hf hNu,M]

end QtSelection.LR.Hive.Measure
