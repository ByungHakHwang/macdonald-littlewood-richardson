import QtSelection.LR.Horn.Spectra.SchubertPieriGrassmannianChart
import QtSelection.LR.Horn.Spectra.SchubertCellColumnPolynomial

/-!
# Moving the frame by its horizontal pivot gaps

The simultaneous pivot shear changes the distinguished frame while
leaving the ambient plane unchanged. This identifies the smaller-cell
and gap coordinates with the moving-frame weak incidence locally.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

theorem det_one_add_pieriPivotGapShearPart_ne_zero (s t : Fin p → Fin n) (ht : StrictMono t)
    (hSep : ∀ i j, i < j → s i < t j) (z : PieriPivotGap s t → ℂ) :
    (1 + pieriPivotGapShearPart s t z).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (pieriPivotGapShear_inverse s t ht hSep z).1

theorem det_one_sub_pieriPivotGapShearPart_ne_zero (s t : Fin p → Fin n) (ht : StrictMono t)
    (hSep : ∀ i j, i < j → s i < t j) (z : PieriPivotGap s t → ℂ) :
    (1 - pieriPivotGapShearPart s t z).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (pieriPivotGapShear_inverse s t ht hSep z).2

variable (T : Finset (Fin n)) (hT : T.card = p) (s : Fin p → Fin n)
  (hs : StrictMono s) (hLe : ∀ i, T.orderEmbOfFin hT i ≤ s i)
  (hSep : ∀ i j, i < j → s i < T.orderEmbOfFin hT j)

end QtSelection.LR.Horn
