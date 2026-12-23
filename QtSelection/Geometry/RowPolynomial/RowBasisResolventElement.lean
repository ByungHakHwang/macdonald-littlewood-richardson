import QtSelection.Geometry.RowPolynomial.RowBasisResolvent

/-!
# The resolvent relations in the row quotient

A row resolvent represents the corresponding vertical monomial divided by
the parameter minus the horizontal coordinate.
-/

noncomputable section

open Polynomial

namespace QtSelection.Geometry.RowPolynomials

variable {R : Type*} [CommRing R] {height : ℕ}
variable (rows : RowPolynomials R height)

private abbrev RowRing := Polynomial (Polynomial R) ⧸ rows.ideal

local notation "Q" => RowRing rows

/-- The class of a constant in the iterated-polynomial row quotient. -/
def rowConstant (r : R) : Q :=
  Ideal.Quotient.mk rows.ideal (C (C r))

/-- The class of the horizontal variable in the iterated-polynomial row quotient. -/
def rowHorizontal : Q :=
  Ideal.Quotient.mk rows.ideal (C X)

/-- The class of the vertical variable in the iterated-polynomial row quotient. -/
def rowVertical : Q :=
  Ideal.Quotient.mk rows.ideal X

/-- Insert the one-variable resolvent polynomial into a row. -/
def rowResolventClass (u₀ : R) (i : ℕ) (unit : Rˣ) : Q :=
  Ideal.Quotient.mk rows.ideal (Polynomial.monomial i (rows.rowResolventPolynomial u₀ i unit))

/-- Multiplication by the denominator clears the horizontal inverse in the
chosen row. The result is the corresponding power of the vertical variable. -/
theorem sub_rowHorizontal_mul_rowResolventClass (u₀ : R) (i : ℕ) (unit : Rˣ)
    (hu : (unit : R) = (rows.polynomial i).eval u₀) :
    (rows.rowConstant u₀ - rows.rowHorizontal) * rows.rowResolventClass u₀ i unit =
      rows.rowVertical ^ i := by
  let Rq := Ideal.Quotient.mk rows.ideal
  change (Rq (C (C u₀)) - Rq (C X)) *
      Rq (monomial i (rows.rowResolventPolynomial u₀ i unit)) = Rq X ^ i
  rw [← map_sub Rq, ← map_mul Rq, ← map_pow Rq, ← sub_eq_zero,
    ← map_sub Rq, Ideal.Quotient.eq_zero_iff_mem, ← map_sub Polynomial.C]
  intro j
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_monomial, Polynomial.coeff_X_pow]
  by_cases e : i = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl]
    exact rows.rowPolynomial_dvd_mul_rowResolvent_sub_one u₀ i unit hu
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e), mul_zero, sub_zero]
    exact dvd_zero _

end QtSelection.Geometry.RowPolynomials
