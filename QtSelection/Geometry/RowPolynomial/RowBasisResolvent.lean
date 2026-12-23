import QtSelection.Geometry.RowPolynomial
import QtSelection.Geometry.RowPolynomial.Resolvent

/-!
# Coordinates of a row resolvent in the standard quotient basis

Replacing a last-cell monomial by a vertical power times a resolvent
changes exactly the coordinates in its own row.
-/

noncomputable section

open Polynomial

namespace QtSelection.Geometry.RowPolynomials

open RowPolynomial

variable {R : Type*} [CommRing R] [Nontrivial R] {height : ℕ}
variable (rows : RowPolynomials R height)

omit [Nontrivial R] in
private theorem evalRingHom_comp_C (u₀ : R) :
    (Polynomial.evalRingHom u₀).comp Polynomial.C = RingHom.id R := by
  ext a
  exact Polynomial.eval_C

/-- The resolvent in the row of (y)-degree (i), evaluated at a parameter
where its row polynomial has invertible value. -/
def rowResolventPolynomial (u₀ : R) (i : ℕ) (unit : Rˣ) : Polynomial R :=
  resolvent (rows.polynomial i) (Polynomial.evalRingHom u₀) unit

private theorem rowResolventPolynomial_modByMonic (u₀ : R) (i : ℕ) (unit : Rˣ)
    (hi : 0 < (rows.polynomial i).natDegree) :
    rows.rowResolventPolynomial u₀ i unit %ₘ rows.polynomial i =
      rows.rowResolventPolynomial u₀ i unit := by
  have h := resolvent_modByMonic (rows.monic i) hi (Polynomial.evalRingHom u₀) unit
  rwa [Polynomial.map_map, evalRingHom_comp_C, Polynomial.map_id] at h

omit [Nontrivial R] in
/-- Before taking the quotient, multiplication by (u-x) on the (i)-th
row resolvent leaves the (i)-th vertical monomial modulo its row relation. -/
theorem rowPolynomial_dvd_mul_rowResolvent_sub_one (u₀ : R) (i : ℕ) (unit : Rˣ)
    (hu : (unit : R) = (rows.polynomial i).eval u₀) :
    rows.polynomial i ∣ (C u₀ - X) * rows.rowResolventPolynomial u₀ i unit - 1 := by
  let F := rows.polynomial i
  let a := AdjoinRoot.root F
  let g := (algebraMap R (AdjoinRoot F)).comp (Polynomial.evalRingHom u₀)
  let u := Units.map (algebraMap R (AdjoinRoot F)).toMonoidHom unit
  have hunit : (u : AdjoinRoot F) = g F := congrArg (algebraMap R (AdjoinRoot F)) hu
  have hC : g.comp Polynomial.C = algebraMap R (AdjoinRoot F) := by
    rw [RingHom.comp_assoc, evalRingHom_comp_C, RingHom.comp_id]
  have hx : F.eval₂ (g.comp Polynomial.C) a = 0 := by
    rw [hC, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_self
  have h := eval_resolvent_mul F g u hunit a hx
  have hrel : resolvent F g u = (rows.rowResolventPolynomial u₀ i unit).map
      (algebraMap R (AdjoinRoot F)) := by
    simp [rowResolventPolynomial, resolvent, Polynomial.map_map, F, g, u]
  rw [hrel, Polynomial.eval_map, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq] at h
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub, map_mul, map_sub, map_one, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  have hparam : g X = algebraMap R (AdjoinRoot F) u₀ := by simp [g]
  rw [hparam] at h
  exact sub_eq_zero.mpr h

omit [Nontrivial R] in
/-- The vector supported in a single row, expanded in the monomial basis. -/
theorem quotientBasis_repr_rowPolynomial (i : ℕ) (p : Polynomial R)
    (c : Σ j : Fin height, Fin (rows.polynomial j).natDegree) :
    rows.quotientBasis.repr (Ideal.Quotient.mk rows.ideal (Polynomial.monomial i p)) c =
      if (c.1 : ℕ) = i then (p %ₘ rows.polynomial i).coeff c.2.val else 0 := by
  rw [quotientBasis, Module.Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    quotientEquiv_mk, Pi.basis_repr, coeffRows_apply, Polynomial.coeff_monomial]
  by_cases h : i = (c.1 : ℕ)
  · simp only [h, ite_true, AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
      AdjoinRoot.modByMonicHom_mk]
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), map_zero, Finsupp.zero_apply]

/-- A row resolvent vanishes on every other row coordinate, and its highest
coordinate in its own row is the inverse value of its row polynomial. -/
theorem quotientBasis_repr_rowResolvent_last (u₀ : R) (i : Fin height) (unit : Rˣ)
    (hi : 0 < (rows.polynomial i).natDegree) :
    rows.quotientBasis.repr
      (Ideal.Quotient.mk rows.ideal (Polynomial.monomial (i : ℕ) (rows.rowResolventPolynomial u₀ i unit)))
      ⟨i, ⟨(rows.polynomial i).natDegree - 1, Nat.sub_lt hi Nat.one_pos⟩⟩ = (↑unit⁻¹ : R) := by
  rw [quotientBasis_repr_rowPolynomial, ite_eq_left rfl, rowResolventPolynomial_modByMonic rows _ _ _ hi]
  exact resolvent_coeff_last (rows.monic i) hi (Polynomial.evalRingHom u₀) unit

end QtSelection.Geometry.RowPolynomials
