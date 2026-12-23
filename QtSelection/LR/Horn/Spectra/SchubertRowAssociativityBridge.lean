import QtSelection.LR.Horn.Spectra.SchubertPieriUniqueness
import QtSelection.LR.Horn.Spectra.SchubertRectangleLRAssociativity

/-!
# Enumerative comparison from geometric row associativity

The LR numbers and the actual generic plane counts have the same Pieri
coefficients. Only associativity with a row factor is required to finish
the comparison of their full structure constants.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- The sole comparison needed after computing horizontal Pieri is row
associativity for the actual generic plane counts. -/
theorem schubertIntersectionNumber_eq_coefficient_of_rowPieriAssociative
    (hp₀ : 0 < p) (hq : p < n)
    (h : @RowPieriAssociative n p (schubertLabelFintype hq.le) (schubertIntersectionNumber hq.le))
    (A B C : SchubertLabel n p) :
    schubertIntersectionNumber hq.le A B C = coefficient A.val B.val C.val := by
  let _ := schubertLabelFintype hq.le
  let c (A B C : SchubertLabel n p) := coefficient A.val B.val C.val
  have hLR : RowPieriAssociative c := by
    intro A B R C _ _
    exact coefficient_sum_assoc_rectangle A.val B.val R.val C
  have heq := eq_of_rowPieriAssociative hp₀ (schubertIntersectionNumber hq.le) c h hLR
    (fun A R C _ hR ↦ schubertIntersectionNumber_eq_coefficient_of_row hq.le hp₀ hq A R C hR)
    (fun _ _ _ _ _ ↦ rfl)
  rw [heq]

/-- Associativity for the actual generic counts with one row factor implies
the top-degree enumerative formula. -/
theorem topDegreeSchubertIntersectionFormula_of_rowPieriAssociative
    (h : ∀ {p : ℕ} (_ : 0 < p) (hq : p < n),
      @RowPieriAssociative n p (schubertLabelFintype hq.le) (schubertIntersectionNumber hq.le)) :
    TopDegreeSchubertIntersectionFormula n :=
  topDegreeSchubertIntersectionFormula_of_numbers fun hp₀ hq ↦
    schubertIntersectionNumber_eq_coefficient_of_rowPieriAssociative hp₀ hq (h hp₀ hq)

end QtSelection.LR.Horn
