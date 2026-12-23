import QtSelection.LR.Horn.Spectra.SchubertHeadDualCount
import QtSelection.LR.Horn.Spectra.SchubertRowWidthCriterion

/-!
# Transposition of the actual rectangular intersection numbers

Reflected complementation transposes an index diagram and preserves
the exact generic fibre cardinality. Consequently either side of the
rectangle may have width at most two in the enumerative comparison.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {n p : ℕ}

/-- Transpose a label and exchange the rank and codimension. -/
def transposeSchubertLabel (hp : p ≤ n) (A : SchubertLabel n p) : SchubertLabel n (n-p) :=
  ⟨A.val.transpose, by
    rw [YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose, Nat.sub_sub_self hp]
    exact ⟨A.property.2, A.property.1⟩⟩

private theorem card_transposeSchubertLabel (hp : p ≤ n) (A : SchubertLabel n p) :
    (transposeSchubertLabel hp A).val.card = A.val.card := YoungDiagram.card_transpose _

private theorem schubertLabelSlots_transposeEquiv (hp : p ≤ n) (A : SchubertLabel n p) :
    schubertLabelSlots (Nat.sub_le n p) (transposeSchubertLabel hp A) = reflectedComplement (schubertLabelSlots hp A) := by
  apply eq_of_pi_eq_of_card_eq
  · rw [pi_reflectedComplement, pi_schubertLabelSlots, pi_schubertLabelSlots]
    rfl
  · rw [card_reflectedComplement, card_schubertLabelSlots, card_schubertLabelSlots]

private theorem schubertTripleHeadIndices_transpose (hp : p ≤ n) (A B C : SchubertLabel n p) :
    (fun j ↦ reflectedComplement (schubertTripleHeadIndices hp A B C j)) =
      schubertTripleHeadIndices (Nat.sub_le n p) (transposeSchubertLabel hp A)
        (transposeSchubertLabel hp B) (transposeSchubertLabel hp C) := by
  have h (D : SchubertLabel n p) :
      reflectedComplement (schubertLabelSlots hp (schubertLabelDual hp D)) =
        schubertLabelSlots (Nat.sub_le n p) (schubertLabelDual (Nat.sub_le n p) (transposeSchubertLabel hp D)) := by
    simp only [schubertLabelSlots_dual, schubertLabelSlots_transposeEquiv, reflectedComplement_map_rev]
  funext j
  fin_cases j
  · exact h A
  · exact h B
  · exact (schubertLabelSlots_transposeEquiv hp C).symm

/-- Transposed rectangle labels have the same actual Schubert
intersection number. -/
theorem schubertIntersectionNumber_transpose (hp : p ≤ n) (A B C : SchubertLabel n p) :
    schubertIntersectionNumber hp A B C = schubertIntersectionNumber (Nat.sub_le n p)
      (transposeSchubertLabel hp A) (transposeSchubertLabel hp B) (transposeSchubertLabel hp C) := by
  let A' := transposeSchubertLabel hp A
  let B' := transposeSchubertLabel hp B
  let C' := transposeSchubertLabel hp C
  let h' := Nat.sub_le n p
  by_cases hD : C.val.card = A.val.card + B.val.card
  · have hD' : C'.val.card = A'.val.card + B'.val.card := by
      simpa only [A', B', C', card_transposeSchubertLabel] using hD
    rw [← headFlagIntersectionNumber_schubertTriple hp A B C hD,
      ← headFlagIntersectionNumber_schubertTriple h' A' B' C' hD']
    let K := schubertTripleHeadIndices hp A B C
    let K' : Fin 3 → Finset (Fin n) := fun j ↦ reflectedComplement (K j)
    have hK : K' = schubertTripleHeadIndices h' A' B' C' := schubertTripleHeadIndices_transpose hp A B C
    have hBound : (n-p)*(n-(n-p)) + ∑ j, (pi (K' j)).card ≤
        Fintype.card (Fin 3) * ((n-p)*(n-(n-p))) := by
      rw [hK]
      exact schubertTripleHeadIndices_degree_bound h' A' B' C' hD'
    exact (headFlagIntersectionNumber_reflectedComplement K (card_schubertTripleHeadIndices hp A B C) hp
      (schubertTripleHeadIndices_degree_bound hp A B C hD) hBound).trans
      (headFlagIntersectionNumber_congr hK _ _ h' hBound (schubertTripleHeadIndices_degree_bound h' A' B' C' hD'))
  · have hD' : C'.val.card ≠ A'.val.card + B'.val.card := by
      simpa only [A', B', C', card_transposeSchubertLabel] using hD
    exact (schubertIntersectionNumber_eq_zero_of_card_ne hp A B C hD).trans
      (schubertIntersectionNumber_eq_zero_of_card_ne h' A' B' C' hD').symm

/-- Generic counts agree with tableau LR coefficients in every rectangle
of height at most two. -/
theorem schubertIntersectionNumber_eq_coefficient_of_height_le_two (hp₀ : 0 < p) (hq : p < n)
    (hp₂ : p ≤ 2) (A B C : SchubertLabel n p) :
    schubertIntersectionNumber hq.le A B C = coefficient A.val B.val C.val := by
  rw [schubertIntersectionNumber_transpose]
  have h := schubertIntersectionNumber_eq_coefficient_of_width_le_two (Nat.sub_pos_of_lt hq)
    (by omega : n-p < n) (by omega : n-(n-p) ≤ 2) (transposeSchubertLabel hq.le A)
    (transposeSchubertLabel hq.le B) (transposeSchubertLabel hq.le C)
  simpa only [transposeSchubertLabel, coefficient_transpose] using h

/-- Transposition restricts the interior row projection argument to
rectangle heights from three to half the ambient dimension. -/
theorem topDegreeSchubertIntersectionFormula_of_interiorRowProjection_halfRanks
    (h : ∀ {p : ℕ} (_ : 2 < p) (_ : p ≤ n-p) (hq : p < n) d, 1 < d → d < n-p →
      @SchubertRowProjectionAt n p (schubertLabelFintype hq.le) hq.le d) :
    TopDegreeSchubertIntersectionFormula n := by
  apply topDegreeSchubertIntersectionFormula_of_numbers
  intro p hp₀ hq A B C
  have hSmall {r : ℕ} (hr : 0 < r) (hr' : r < n) (hHalf : r ≤ n-r)
      (D E F : SchubertLabel n r) : schubertIntersectionNumber hr'.le D E F = coefficient D.val E.val F.val := by
    by_cases hr₂ : r ≤ 2
    · exact schubertIntersectionNumber_eq_coefficient_of_height_le_two hr hr' hr₂ D E F
    let _ := schubertLabelFintype hr'.le
    apply schubertIntersectionNumber_eq_coefficient_of_rowPieriAssociative hr hr'
    apply rowPieriAssociative_of_schubertRowProjection
    exact schubertRowProjection_of_interior hr hr' (h (by omega) hHalf hr')
  by_cases hHalf : p ≤ n-p
  · exact hSmall hp₀ hq hHalf A B C
  rw [schubertIntersectionNumber_transpose]
  have h' := hSmall (Nat.sub_pos_of_lt hq) (by omega : n-p < n) (by omega : n-p ≤ n-(n-p))
    (transposeSchubertLabel hq.le A) (transposeSchubertLabel hq.le B) (transposeSchubertLabel hq.le C)
  simpa only [transposeSchubertLabel, coefficient_transpose] using h'

end QtSelection.LR.Horn
