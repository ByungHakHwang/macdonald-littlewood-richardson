import QtSelection.Algebra.SelectedColumnDeterminant
import QtSelection.Geometry.RowPolynomial.RowBasisResolvent
import Mathlib.LinearAlgebra.Determinant

/-!
# Alternation determinants in the monomial row basis

Selected columns are the last cells of the selected rows. A replacement
resolvent is supported in its target row. The determinant is zero if a
selected row is missing and is an inverse row product in the diagonal case.
-/

noncomputable section

open Polynomial

namespace QtSelection.Geometry.RowPolynomials

variable {R : Type*} [CommRing R] {height : ℕ}
variable (rows : RowPolynomials R height)

private abbrev RowQuotientCell := Σ i : Fin height, Fin (rows.polynomial i).natDegree

local notation "Cell" => RowQuotientCell rows
local notation "Quotient" => (Polynomial (Polynomial R) ⧸ rows.ideal)

private def lastCell (i : Fin height) (hi : 0 < (rows.polynomial i).natDegree) : Cell :=
  ⟨i, ⟨(rows.polynomial i).natDegree - 1, Nat.sub_lt hi Nat.one_pos⟩⟩

private def markedCell (selected : Finset (Fin height)) (c : Cell) : Prop :=
  c.1 ∈ selected ∧ c.2.val + 1 = (rows.polynomial c.1).natDegree

private theorem markedCell_lastCell (selected : Finset (Fin height))
    (i : Fin height) (hi : 0 < (rows.polynomial i).natDegree) (hmem : i ∈ selected) :
    rows.markedCell selected (rows.lastCell i hi) := by
  exact ⟨hmem, Nat.sub_add_cancel hi⟩

private theorem eq_lastCell_of_marked (selected : Finset (Fin height))
    (c : Cell) (hc : rows.markedCell selected c) (hi : 0 < (rows.polynomial c.1).natDegree) :
    c = rows.lastCell c.1 hi := by
  rcases c with ⟨i, j⟩
  have hj : j.val + 1 = (rows.polynomial i).natDegree := hc.2
  change 0 < (rows.polynomial i).natDegree at hi
  have he : j = ⟨(rows.polynomial i).natDegree - 1, Nat.sub_lt hi Nat.one_pos⟩ := by
    apply Fin.ext
    change j.val = (rows.polynomial i).natDegree - 1
    omega
  exact Sigma.ext rfl (heq_of_eq he)

private def rowResolventElement (u₀ : R) (i : ℕ) (unit : Rˣ) : Quotient :=
  Ideal.Quotient.mk rows.ideal (Polynomial.monomial i (rows.rowResolventPolynomial u₀ i unit))

/-- The basis family with each selected last row cell replaced by a row
resolvent; unselected columns retain the original Ferrers monomial. -/
def rowResolventReplacement (u₀ : R) (selected : Finset (Fin height))
    (target : Fin height → ℕ) (units : ℕ → Rˣ) (c : Cell) : Quotient := by
  classical
  exact if rows.markedCell selected c then
    rows.rowResolventElement u₀ (target c.1) (units (target c.1)) else rows.quotientBasis c

private theorem repr_rowResolventElement_eq_zero_of_ne (u₀ : R) (i : ℕ) (unit : Rˣ)
    (c : Cell) (hc : c.1.val ≠ i) :
    rows.quotientBasis.repr (rows.rowResolventElement u₀ i unit) c = 0 := by
  rw [rowResolventElement, quotientBasis_repr_rowPolynomial, ite_eq_right hc]

/-- If a selected row is not the target of any replacement, its last
coordinate vanishes in every column. -/
theorem det_rowResolventReplacement_eq_zero_of_missing
    (u₀ : R) (selected : Finset (Fin height)) (target : Fin height → ℕ) (units : ℕ → Rˣ)
    (i : Fin height) (hi : 0 < (rows.polynomial i).natDegree) (hmem : i ∈ selected)
    (hMissing : ∀ j ∈ selected, target j ≠ i.val) :
    rows.quotientBasis.det (rows.rowResolventReplacement u₀ selected target units) = 0 := by
  classical
  rw [Module.Basis.det_apply]
  apply Matrix.det_eq_zero_of_row_eq_zero (rows.lastCell i hi)
  intro c
  change rows.quotientBasis.repr (rows.rowResolventReplacement u₀ selected target units c)
    (rows.lastCell i hi) = 0
  rw [rowResolventReplacement]
  split_ifs with hc
  · exact rows.repr_rowResolventElement_eq_zero_of_ne _ _ _ _ (hMissing _ hc.1).symm
  · rw [Module.Basis.repr_self]
    exact Finsupp.single_eq_of_ne (fun e ↦ hc (e ▸ rows.markedCell_lastCell selected i hi hmem))

variable [Nontrivial R]

/-- When each replacement targets its assigned row, alternation is the
product of the inverses of the selected row polynomials. -/
theorem det_rowResolventReplacement_eq_prod
    (u₀ : R) (selected : Finset (Fin height)) (units : ℕ → Rˣ)
    (hpos : ∀ i ∈ selected, 0 < (rows.polynomial i).natDegree) :
    rows.quotientBasis.det (rows.rowResolventReplacement u₀ selected Fin.val units) =
      ∏ i ∈ selected, (↑(units i.val)⁻¹ : R) := by
  classical
  let b := rows.quotientBasis
  let V := rows.rowResolventReplacement u₀ selected Fin.val units
  let M := b.toMatrix V
  let sel : Finset Cell := Finset.univ.filter (rows.markedCell selected)
  let last : selected ↪ Cell :=
    ⟨fun i ↦ rows.lastCell i.val (hpos i.val i.prop), fun _ _ h ↦
      Subtype.ext (congrArg Sigma.fst h)⟩
  have hsel (c : Cell) : c ∈ sel ↔ rows.markedCell selected c := by simp [sel]
  have hmap : sel = selected.attach.map last := by
    ext c
    rw [hsel, Finset.mem_map]
    constructor
    · intro hc
      exact ⟨⟨c.1, hc.1⟩, Finset.mem_attach _ _, (rows.eq_lastCell_of_marked selected c hc
        (hpos c.1 hc.1)).symm⟩
    · rintro ⟨i, _, rfl⟩
      exact rows.markedCell_lastCell selected i.val (hpos i.val i.prop) i.prop
  have hOut (i j : Cell) (hj : j ∉ sel) (hne : i ≠ j) : M i j = 0 := by
    change b.repr (V j) i = 0
    rw [show V j = b j from by
      simp only [V, b, rowResolventReplacement, ite_eq_right (fun h ↦ hj ((hsel j).2 h))],
      Module.Basis.repr_self]
    exact Finsupp.single_eq_of_ne hne
  have hIn (i j : Cell) (hi : i ∈ sel) (hj : j ∈ sel) (hne : i ≠ j) : M i j = 0 := by
    have hmi := (hsel i).1 hi
    have hmj := (hsel j).1 hj
    have hRow : (i.1 : ℕ) ≠ j.1.val := by
      intro e
      apply hne
      calc
        i = last ⟨i.1, hmi.1⟩ := rows.eq_lastCell_of_marked selected i hmi (hpos _ hmi.1)
        _ = last ⟨j.1, hmj.1⟩ := congrArg last (Subtype.ext (Fin.ext e))
        _ = j := (rows.eq_lastCell_of_marked selected j hmj (hpos _ hmj.1)).symm
    change rows.quotientBasis.repr (V j) i = 0
    dsimp only [V]
    rw [rowResolventReplacement, ite_eq_left hmj]
    exact rows.repr_rowResolventElement_eq_zero_of_ne _ _ _ _ hRow
  rw [Module.Basis.det_apply, show rows.quotientBasis.toMatrix _ = M from rfl,
    QtSelection.Algebra.det_eq_prod_diag_of_selected_columns M sel hOut hIn]
  have hUnit (c : Cell) (_ : c ∈ Finset.univ) (hc : c ∉ sel) : M c c = 1 := by
    change b.repr (V c) c = 1
    rw [show V c = b c from by
      simp only [V, b, rowResolventReplacement, ite_eq_right (fun h ↦ hc ((hsel c).2 h))],
      Module.Basis.repr_self, Finsupp.single_eq_same]
  rw [← Finset.prod_subset (Finset.subset_univ sel) hUnit, hmap, Finset.prod_map,
    ← Finset.prod_attach selected (fun i : Fin height ↦ (↑(units i.val)⁻¹ : R))]
  apply Finset.prod_congr rfl
  intro i _
  change rows.quotientBasis.repr (V (rows.lastCell i.val (hpos _ i.prop)))
    (rows.lastCell i.val (hpos _ i.prop)) = _
  dsimp only [V]
  simp only [rowResolventReplacement, ite_eq_left (rows.markedCell_lastCell selected i.val
    (hpos i.val i.prop) i.prop)]
  exact rows.quotientBasis_repr_rowResolvent_last u₀ i.val (units i.val.val) (hpos i.val i.prop)

end QtSelection.Geometry.RowPolynomials
