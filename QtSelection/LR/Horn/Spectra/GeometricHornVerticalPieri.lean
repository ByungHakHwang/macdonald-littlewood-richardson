import QtSelection.LR.Horn.RankOnePieri
import QtSelection.LR.Horn.Spectra.GeometricHornHorizontalPieri
import QtSelection.LR.Horn.Spectra.GeometricHornPieriDuality

/-!
# The vertical Pieri comparison for geometric Horn tests

Transposition gives the top-degree comparison for a one-column input.
The two input flag conditions may be exchanged, so either input can be
the row or column.
-/

namespace QtSelection.LR.Horn

/-- Exchanging the two input index sets preserves geometric Horn incidence. -/
theorem GeometricHornIndices.swap {n : ℕ} {I J K : Finset (Fin n)}
    (h : GeometricHornIndices I J K) : GeometricHornIndices J I K := by
  obtain ⟨p, q, eA, eB, eC, hp, hq, hA, hB, hC, rfl, rfl, rfl, hAll⟩ := h
  refine ⟨p, q, eB, eA, eC, hp, hq, hB, hA, hC, rfl, rfl, rfl, fun T ↦ ?_⟩
  obtain ⟨W, hW, hInc⟩ := hAll ![T 1, T 0, T 2]
  refine ⟨W, hW, fun j i ↦ ?_⟩
  fin_cases j
  · exact hInc 1 i
  · exact hInc 0 i
  · exact hInc 2 i

/-- At top degree a one-column right input gives exactly the positive LR tests. -/
theorem geometricHornIndices_iff_coefficient_pos_of_pi_eq_column_right
    {n d : ℕ} {I J K : Finset (Fin n)} (hI : I.card = K.card) (hJ : J.card = K.card)
    (hp : 0 < K.card) (hProper : K.card < n) (hColumn : pi J = (rowShape d).transpose)
    (hDegree : (pi K).card = (pi I).card + d) :
    GeometricHornIndices I J K ↔ 0 < coefficient (pi I) (pi J) (pi K) := by
  apply geometricHornIndices_iff_coefficient_pos_of_column_of_row hColumn
  have hRow : pi (reflectedComplement J) = rowShape d := by
    simp only [pi_reflectedComplement, hColumn, YoungDiagram.transpose_transpose]
  have h := geometricHornIndices_iff_coefficient_pos_of_pi_eq_rowShape_right
    (I := reflectedComplement I) (J := reflectedComplement J) (K := reflectedComplement K)
    (by simp only [card_reflectedComplement, hI]) (by simp only [card_reflectedComplement, hJ])
    (by rw [card_reflectedComplement]; omega) (by rw [card_reflectedComplement]; omega) hRow
    (by simpa only [pi_reflectedComplement, YoungDiagram.card_transpose] using hDegree)
  simpa only [hRow] using h

/-- The horizontal Pieri comparison also holds with the row on the left. -/
theorem geometricHornIndices_iff_coefficient_pos_of_pi_eq_rowShape_left
    {n d : ℕ} {I J K : Finset (Fin n)} (hI : I.card = K.card) (hJ : J.card = K.card)
    (hp : 0 < K.card) (hProper : K.card < n) (hRow : pi I = rowShape d)
    (hDegree : (pi K).card = (pi J).card + d) :
    GeometricHornIndices I J K ↔ 0 < coefficient (pi I) (pi J) (pi K) := by
  rw [coefficient_comm]
  have hSwap : GeometricHornIndices I J K ↔ GeometricHornIndices J I K :=
    ⟨GeometricHornIndices.swap, GeometricHornIndices.swap⟩
  exact hSwap.trans
    (geometricHornIndices_iff_coefficient_pos_of_pi_eq_rowShape_right hJ hI hp hProper hRow hDegree)

/-- The vertical Pieri comparison also holds with the column on the left. -/
theorem geometricHornIndices_iff_coefficient_pos_of_pi_eq_column_left
    {n d : ℕ} {I J K : Finset (Fin n)} (hI : I.card = K.card) (hJ : J.card = K.card)
    (hp : 0 < K.card) (hProper : K.card < n) (hColumn : pi I = (rowShape d).transpose)
    (hDegree : (pi K).card = (pi J).card + d) :
    GeometricHornIndices I J K ↔ 0 < coefficient (pi I) (pi J) (pi K) := by
  rw [coefficient_comm]
  have hSwap : GeometricHornIndices I J K ↔ GeometricHornIndices J I K :=
    ⟨GeometricHornIndices.swap, GeometricHornIndices.swap⟩
  exact hSwap.trans
    (geometricHornIndices_iff_coefficient_pos_of_pi_eq_column_right hJ hI hp hProper hColumn hDegree)

end QtSelection.LR.Horn
