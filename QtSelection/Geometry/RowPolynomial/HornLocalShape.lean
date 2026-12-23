import QtSelection.Geometry.RowPolynomial.LocalShape
import QtSelection.LR.Horn.Criterion

/-!
# Horn tests of the local shapes of three row charts
-/

noncomputable section

namespace QtSelection.Geometry.RowPolynomials

open QtSelection.LR.Horn

variable {R : Type*} [CommRing R] [IsDomain R] {r₁ r₂ : ℕ}
  (L : RowPolynomials R r₁) (M : RowPolynomials R r₂) (N : RowPolynomials R (r₁ + r₂))

/-- The row divisibilities indexed by positive Schur coefficients. -/
def HornRowDivisibilities : Prop :=
  ∀ (I : Finset (Fin r₁)) (J : Finset (Fin r₂)) (K : Finset (Fin (r₁ + r₂))),
    K.card = I.card + J.card → 0 < LR.coefficient (pi I) (pi J) (pi K) →
    L.rowProduct (I.map Fin.valEmbedding) * M.rowProduct (J.map Fin.valEmbedding) ∣
      N.rowProduct (K.map Fin.valEmbedding)

/-- At each centre the row divisibilities imply all the two-block Horn
inequalities for the actual local shapes. -/
theorem twoBlockInequalities_localShape (hDiv : HornRowDivisibilities L M N) (z : R) :
    TwoBlockInequalities (diagramSpectrum (n := r₁) (L.localShape z))
      (diagramSpectrum (n := r₂) (M.localShape z)) (diagramSpectrum (N.localShape z)) := by
  intro I J K hcard hLR
  have h := sum_localRowLengths_le_of_dvd (hDiv I J K hcard hLR) z
  simp only [Finset.sum_map, Fin.valEmbedding_apply] at h
  unfold diagramSpectrum
  exact_mod_cast h

/-- Summing the row lengths through any bound on the diagram height gives its size. -/
theorem sum_diagram_rowLen_eq_card {n : ℕ} (D : YoungDiagram) (hD : D.colLen 0 ≤ n) :
    (∑ i : Fin n, (D.rowLen i : ℝ)) = (D.card : ℝ) := by
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range, ← YoungDiagram.card_eq_sum_range_rowLen D hD]

/-- The total row product supplies the trace equality at each centre. -/
theorem traceCondition_localShape
    (hTotal : L.rowProduct (Finset.range r₁) * M.rowProduct (Finset.range r₂) =
      N.rowProduct (Finset.range (r₁ + r₂))) (z : R) :
    TraceCondition (diagramSpectrum (n := r₁) (L.localShape z))
      (diagramSpectrum (n := r₂) (M.localShape z))
      (diagramSpectrum (n := r₁ + r₂) (N.localShape z)) := by
  unfold TraceCondition diagramSpectrum
  rw [sum_diagram_rowLen_eq_card _ (L.colLen_localShape_le z),
    sum_diagram_rowLen_eq_card _ (M.colLen_localShape_le z),
    sum_diagram_rowLen_eq_card _ (N.colLen_localShape_le z)]
  exact_mod_cast card_localShape_eq_of_total_rowProduct_eq hTotal z

/-- Subject to the bounded-length Horn sufficiency theorem, the total
row product and its Horn divisibilities certify LR positivity at all centres. -/
theorem coefficient_pos_localShape_of_hornDivisibilities (hCone : RessayreSufficiency r₁ r₂)
    (hTotal : L.rowProduct (Finset.range r₁) * M.rowProduct (Finset.range r₂) =
      N.rowProduct (Finset.range (r₁ + r₂)))
    (hDiv : HornRowDivisibilities L M N) (z : R) :
    0 < LR.coefficient (L.localShape z) (M.localShape z) (N.localShape z) :=
  coefficient_pos_of_twoBlockInequalities hCone
    (L.colLen_localShape_le z) (M.colLen_localShape_le z) (N.colLen_localShape_le z)
    (traceCondition_localShape L M N hTotal z) (twoBlockInequalities_localShape L M N hDiv z)

end QtSelection.Geometry.RowPolynomials
