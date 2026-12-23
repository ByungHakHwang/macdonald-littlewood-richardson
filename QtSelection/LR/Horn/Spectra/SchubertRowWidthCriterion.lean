import QtSelection.LR.Horn.Spectra.SchubertChevalleyProjection
import QtSelection.LR.Horn.Spectra.SchubertMaxRowProjection
import QtSelection.LR.Horn.Spectra.SchubertZeroRowProjection

/-!
# Reduction of the row projection formula to the interior widths

The zero, one-box and maximal-width row projection formulas hold for
actual generic Schubert intersections. Hence the projection formula
follows from its instances for the interior widths.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {n p q : ℕ}

/-- The four-flag projection identity restricted to one row size. -/
def SchubertRowProjectionAt [Fintype (SchubertLabel n p)] (hp : p ≤ n) (d : ℕ) : Prop :=
  ∀ (A B R C : SchubertLabel n p), R.val = rowShape d →
    ∀ hD : C.val.card = A.val.card + B.val.card + R.val.card,
      headFlagIntersectionNumber (schubertQuadrupleHeadIndices hp A B R C)
        (card_schubertQuadrupleHeadIndices hp A B R C) hp
        (schubertQuadrupleHeadIndices_degree_bound hp A B R C hD) =
      ∑ M, schubertIntersectionNumber hp B R M * schubertIntersectionNumber hp A M C

/-- The three endpoint widths suffice together with the interior cases. -/
theorem schubertRowProjection_of_interior [Fintype (SchubertLabel n p)]
    (hp₀ : 0 < p) (hq : p < n)
    (hInterior : ∀ d, 1 < d → d < n-p → SchubertRowProjectionAt hq.le d) :
    SchubertRowProjection hq.le := by
  intro A B R C d hR hD
  have hd : d ≤ n-p := by simpa [hR, rowShape_rowLen] using R.property.2
  by_cases h0 : d = 0
  · subst d
    exact schubertRowProjection_zero hq.le hp₀ hq A B R C hR hD
  by_cases h1 : d = 1
  · subst d
    exact schubertRowProjection_one hq.le hp₀ hq A B R C hR hD
  by_cases hMax : d = n-p
  · subst d
    cases n with
    | zero => omega
    | succ n => exact schubertRowProjection_max hq.le hp₀ hq A B R C hR hD
  exact hInterior d (by omega) (by omega) A B R C hR hD

/-- Generic Schubert counts equal the tableau coefficient throughout a
rectangle of width at most two. -/
theorem schubertIntersectionNumber_eq_coefficient_of_width_le_two (hp₀ : 0 < p) (hq : p < n)
    (hWidth : n-p ≤ 2) (A B C : SchubertLabel n p) :
    schubertIntersectionNumber hq.le A B C = coefficient A.val B.val C.val := by
  let _ := schubertLabelFintype hq.le
  apply schubertIntersectionNumber_eq_coefficient_of_rowPieriAssociative hp₀ hq
  apply rowPieriAssociative_of_schubertRowProjection
  exact schubertRowProjection_of_interior hp₀ hq (fun d h₁ h₂ ↦ (by omega : False).elim)

end QtSelection.LR.Horn
