import QtSelection.Geometry.RowPolynomial.BetaRowIndices
import QtSelection.Geometry.RowPolynomial.RowBasisDeterminant

/-!
# The Schur shape selected by a row determinant

The selected rows of the monomial basis are indexed by the beta numbers of
one shape. Every different Schur shape with the same number of variables
leaves at least one selected row unused.
-/

noncomputable section

namespace QtSelection.Geometry.RowPolynomials

variable {R : Type*} [CommRing R] [Nontrivial R] {height s : ℕ}
variable (rows : RowPolynomials R height)

omit [Nontrivial R] in
private theorem rowResolventReplacement_eq_of_target_eq
    (u₀ : R) (selected : Finset (Fin height)) (target : Fin height → ℕ) (units : ℕ → Rˣ)
    (hTarget : ∀ i ∈ selected, target i = i.val) :
    rows.rowResolventReplacement u₀ selected target units =
      rows.rowResolventReplacement u₀ selected Fin.val units := by
  classical
  funext c
  simp only [rowResolventReplacement]
  split
  · rename_i hm
    rw [hTarget c.1 hm.1]
  · rfl

open Classical in
/-- The row determinant singles out the Schur shape of the selected rows
when the replacement row indices are the beta numbers of the tested shape. -/
theorem det_rowResolventReplacement_schurShape
    (u₀ : R) (sel : Fin s ↪ Fin height) (target : Fin height → ℕ) (units : ℕ → Rˣ)
    (chosen tested : YoungDiagram)
    (hChosen : chosen.colLen 0 ≤ s) (hTested : tested.colLen 0 ≤ s)
    (hRows : ∀ i, (sel i).val = chosen.betaNumber s i)
    (hTarget : ∀ i, target (sel i) = tested.betaNumber s i)
    (hpos : ∀ i, 0 < (rows.polynomial (sel i)).natDegree) :
    rows.quotientBasis.det
      (rows.rowResolventReplacement u₀ (Finset.univ.map sel) target units) =
      if chosen = tested then ∏ i : Fin s, (↑(units (sel i).val)⁻¹ : R) else 0 := by
  classical
  let selected := Finset.univ.map sel
  by_cases he : chosen = tested
  · subst tested
    rw [ite_eq_left rfl]
    have ht (i : Fin height) (hi : i ∈ selected) : target i = i.val := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact (hTarget j).trans (hRows j).symm
    have hp (i : Fin height) (hi : i ∈ selected) :
        0 < (rows.polynomial i).natDegree := by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact hpos j
    rw [rowResolventReplacement_eq_of_target_eq rows u₀ selected target units ht,
        det_rowResolventReplacement_eq_prod rows u₀ selected units hp, Finset.prod_map]
  · rw [ite_eq_right he]
    obtain ⟨i, hi⟩ := RowPolynomial.exists_betaNumber_missing_of_ne chosen tested hChosen hTested he
    have hm : sel i ∈ selected := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    apply rows.det_rowResolventReplacement_eq_zero_of_missing u₀ selected target units
      (sel i) (hpos i) hm
    intro j hj h
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
    exact hi k ((hRows i).symm.trans (h.symm.trans (hTarget k)))

end QtSelection.Geometry.RowPolynomials
