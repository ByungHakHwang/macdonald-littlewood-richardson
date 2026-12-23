import QtSelection.LR.Hive.Measure.OutputRankExtremalDecomposition

/-!
# Reflected deflation of the canonical output-rank hive

The reflected deflated planar presentation of the canonical hive samples
to the canonical measure of the exchanged conjugate triple.
-/

noncomputable section

namespace QtSelection.LR.Hive.Measure

open Inflation

/-- The reflected dual of the output-rank measure is the canonical
output-rank measure of the exchanged conjugate triple in lattice coordinates. -/
theorem outputRankLatticeMeasure_reflectedDeflation {lam mu nu : YoungDiagram}
    (hOne : coefficient lam mu nu = 1)
    (hReflected : coefficient mu.transpose lam.transpose nu.transpose = 1) :
    let h := outputRankHive hOne
    ∃ (hWidth : outputPart h.val 1 = (nu.transpose.colLen 0 : ℝ))
      (hOutput : ∀ k : Fin (nu.colLen 0), 0 < outputPart h.val (k.val + 1)),
      (reflectedDeflation (outputRankHive_positive hOne) hWidth hOutput).sample =
        (outputRankLatticeMeasure hReflected).val := by
  intro h
  have hB : boundaryMap h.val = realBoundary (shapeBoundary (nu.colLen 0) lam mu nu) :=
    outputRankHive_boundary hOne
  have hWidth : outputPart h.val 1 = (nu.transpose.colLen 0 : ℝ) := by
    rw [YoungDiagram.colLen_transpose]
    exact outputPart_succ_eq_rowLen hB le_rfl 0
  have hOutput (k : Fin (nu.colLen 0)) : 0 < outputPart h.val (k.val + 1) := by
    rw [outputPart_succ_eq_rowLen hB le_rfl k.val]
    exact_mod_cast (rowLen_pos_iff_lt_height nu k.val).mpr k.isLt
  obtain ⟨hL, hR⟩ := input_height_le_output_of_coefficient_pos (hOne.symm ▸ Nat.one_pos)
  obtain ⟨hR', hL'⟩ := input_height_le_output_of_coefficient_pos (hReflected.symm ▸ Nat.one_pos)
  exact ⟨hWidth, hOutput, reflectedDeflation_sample_eq_hive_of_LR_one
    (outputRankHive_positive hOne) hWidth hOutput rfl hL hR
    (by simpa only [YoungDiagram.colLen_transpose] using hL')
    (by simpa only [YoungDiagram.colLen_transpose] using hR')
    (by rw [YoungDiagram.colLen_transpose]) hOne hB
    ⟨_, outputRankHive_positive hReflected⟩ (outputRankHive_boundary hReflected)⟩

end QtSelection.LR.Hive.Measure
