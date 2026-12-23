import QtSelection.LR.Horn.Spectra.SpectralHiveEquivalence
import QtSelection.LR.Horn.Spectra.TwoBlockHornComplete

/-!
# The bounded integral Ressayre criterion
-/

namespace QtSelection.LR.Horn

/-- The size, interlacing, and multiplicity-one tests characterize LR
positivity on partition triples with the two input height bounds. -/
theorem coefficient_pos_iff_size_and_ressayre {p q : ℕ} (D E F : YoungDiagram)
    (hD : D.colLen 0 ≤ p) (hE : E.colLen 0 ≤ q) (hF : F.colLen 0 ≤ p + q) :
    0 < coefficient D E F ↔
      F.card = D.card + E.card ∧
      RessayreInterlacing (diagramSpectrum (n := p) D) (diagramSpectrum (n := q) E) (diagramSpectrum F) ∧
      RessayreInequalities (diagramSpectrum (n := p) D) (diagramSpectrum (n := q) E) (diagramSpectrum F) := by
  have sum_rows {r : ℕ} (L : YoungDiagram) (hL : L.colLen 0 ≤ r) :
      (∑ i : Fin r, diagramSpectrum L i) = (L.card : ℝ) := by
    unfold diagramSpectrum
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range, ← YoungDiagram.card_eq_sum_range_rowLen L hL]
  have hSize : TraceCondition (diagramSpectrum (n := p) D) (diagramSpectrum (n := q) E)
      (diagramSpectrum (n := p + q) F) ↔ F.card = D.card + E.card := by
    rw [TraceCondition, sum_rows D hD, sum_rows E hE, sum_rows F hF]
    exact_mod_cast (eq_comm : D.card + E.card = F.card ↔ F.card = D.card + E.card)
  rw [← (twoBlockSpectra_diagramSpectrum_iff_coefficient_pos D E F hD hE hF)]
  exact (twoBlockSpectra_iff_ressayre (diagramSpectrum_antitone D) (diagramSpectrum_antitone E)
    (diagramSpectrum_antitone F) (diagramSpectrum_nonneg D) (diagramSpectrum_nonneg E)
    (diagramSpectrum_nonneg F)).trans (and_congr_left fun _ ↦ hSize)

end QtSelection.LR.Horn
