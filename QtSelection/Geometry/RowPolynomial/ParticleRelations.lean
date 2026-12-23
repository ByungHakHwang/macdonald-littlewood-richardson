import QtSelection.Geometry.RowPolynomial.AtlasCycle

/-!
# Coordinate relations in the row chart

The named plane presentation carries each row generator to the row
polynomial in the horizontal coordinate times the corresponding power of
the vertical coordinate.
-/

noncomputable section

namespace QtSelection.Geometry.RowPolynomials

open QuadraticChart (Plane PlaneVar)

variable {R : Type*} [CommRing R] {height : ℕ}

/-- The named plane equation contributed by row `i`. -/
theorem aeval_X_x_mul_X_y_pow_mem_namedIdeal (D : RowPolynomials R height) (i : ℕ) :
    Polynomial.aeval (MvPolynomial.X PlaneVar.x : Plane (R := R)) (D.polynomial i) *
      (MvPolynomial.X PlaneVar.y : Plane (R := R)) ^ i ∈ D.namedIdeal := by
  let e := (planeEquiv R).symm.trans (namedPlaneEquiv R)
  have hX : e (Polynomial.C Polynomial.X) = (MvPolynomial.X PlaneVar.x : Plane (R := R)) := by
    rw [← planeEquiv_X_zero (R := R)]
    simp only [e, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, namedPlaneEquiv_X_zero]
  have hY : e Polynomial.X = (MvPolynomial.X PlaneVar.y : Plane (R := R)) := by
    rw [← planeEquiv_X_one (R := R)]
    simp only [e, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, namedPlaneEquiv_X_one]
  have hcoeff (p : Polynomial R) :
      e (Polynomial.C p) = Polynomial.aeval (MvPolynomial.X PlaneVar.x : Plane (R := R)) p := by
    have h :
        e.toAlgHom.comp (Polynomial.CAlgHom : Polynomial R →ₐ[R] Polynomial (Polynomial R)) =
          Polynomial.aeval (MvPolynomial.X PlaneVar.x : Plane (R := R)) :=
      Polynomial.algHom_ext (by
        simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.CAlgHom_apply,
          Polynomial.aeval_X] using hX)
    exact DFunLike.congr_fun h p
  have hmem : e (D.generator i) ∈ D.namedIdeal := by
    change namedPlaneEquiv R ((planeEquiv R).symm (D.generator i)) ∈
      D.planeIdeal.map (namedPlaneEquiv R).toRingHom
    apply Ideal.mem_map_of_mem
    change planeEquiv R ((planeEquiv R).symm (D.generator i)) ∈ D.ideal
    rw [AlgEquiv.apply_symm_apply]
    exact D.generator_mem_ideal i
  rw [generator, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hcoeff, hY] at hmem
  exact hmem

/-- The first row polynomial annihilates the horizontal coordinate. -/
theorem aeval_X_x_polynomial_zero_mem_namedIdeal (D : RowPolynomials R height) :
    Polynomial.aeval (MvPolynomial.X PlaneVar.x : Plane (R := R)) (D.polynomial 0) ∈
      D.namedIdeal := by
  simpa only [pow_zero, mul_one] using D.aeval_X_x_mul_X_y_pow_mem_namedIdeal 0

/-- The vertical coordinate is nilpotent of exponent at most the height. -/
theorem X_y_pow_mem_namedIdeal (D : RowPolynomials R height) :
    (MvPolynomial.X PlaneVar.y : Plane (R := R)) ^ height ∈ D.namedIdeal := by
  simpa only [D.tail_eq_one height le_rfl, map_one, one_mul] using
    D.aeval_X_x_mul_X_y_pow_mem_namedIdeal height

end QtSelection.Geometry.RowPolynomials
