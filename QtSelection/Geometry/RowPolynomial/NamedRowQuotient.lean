import QtSelection.Geometry.RowPolynomial.AtlasCycle

/-!
# The named and iterated presentations of the row quotient

The two presentations use the same standard monomials, with the vertical
exponent indexing the rows in the iterated polynomial presentation.
-/

noncomputable section

namespace QtSelection.Geometry.RowPolynomials

open MonomialChart QuadraticChart

variable {R : Type*} [CommRing R] {height : ℕ}
variable (rows : RowPolynomials R height)

/-- View the named-plane row quotient as an iterated-polynomial quotient. -/
def namedQuotientRowEquiv :
    (Plane (R := R) ⧸ rows.namedIdeal) ≃ₐ[R] (Polynomial (Polynomial R) ⧸ rows.ideal) :=
  rows.namedQuotientEquiv.symm.trans rows.planeQuotientEquiv

/-- The named monomial with horizontal degree (j) and vertical degree
(i) becomes the monomial of row (i) and horizontal degree (j). -/
theorem namedQuotientRowEquiv_mk_word (i j : ℕ) :
    rows.namedQuotientRowEquiv (Ideal.Quotient.mk rows.namedIdeal (word (j, i))) =
      Ideal.Quotient.mk rows.ideal (Polynomial.monomial i (Polynomial.X ^ j)) := by
  let p : MvPolynomial (Fin 2) R := MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i
  have hNamed : rows.namedQuotientEquiv (Ideal.Quotient.mk rows.planeIdeal p) =
      Ideal.Quotient.mk rows.namedIdeal (word (j, i)) := by
    change Ideal.Quotient.mk rows.namedIdeal (namedPlaneEquiv R p) = _
    dsimp only [p]
    rw [map_mul, map_pow, map_pow, namedPlaneEquiv_X_zero, namedPlaneEquiv_X_one]
    rfl
  rw [namedQuotientRowEquiv, AlgEquiv.trans_apply, ← hNamed, AlgEquiv.symm_apply_apply]
  change Ideal.Quotient.mk rows.ideal (planeEquiv R p) = _
  dsimp only [p]
  rw [map_mul, map_pow, map_pow, planeEquiv_X_zero, planeEquiv_X_one,
    ← Polynomial.C_pow, Polynomial.C_mul_X_pow_eq_monomial]

/-- On actual standard monomials the quotient equivalence preserves the
indexed row basis. -/
theorem namedQuotientRowEquiv_mk_basis (i : Fin height) (j : Fin (rows.polynomial i).natDegree) :
    rows.namedQuotientRowEquiv (Ideal.Quotient.mk rows.namedIdeal (word (j.val, i.val))) =
      rows.quotientBasis ⟨i, j⟩ := by
  rw [namedQuotientRowEquiv_mk_word, rows.quotientBasis_apply]

end QtSelection.Geometry.RowPolynomials
