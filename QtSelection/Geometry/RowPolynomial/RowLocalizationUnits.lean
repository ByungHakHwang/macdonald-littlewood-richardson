import QtSelection.Geometry.RowPolynomial

/-!
# Values of row polynomials in the parameter localization
-/

open scoped Polynomial

namespace QtSelection.Geometry.RowPolynomials

variable {R S : Type*} [CommRing R] [CommRing S]
  [Algebra R S] [Algebra R[X] S] [IsScalarTower R R[X] S]

/-- In the localization or any compatible coefficient algebra, evaluating at
the image of the parameter agrees with its image as a polynomial. -/
theorem eval_map_eq_algebraMap (p : R[X]) :
    (p.map (algebraMap R S)).eval (algebraMap R[X] S Polynomial.X) = algebraMap R[X] S p := by
  have h : (Polynomial.aeval (algebraMap R[X] S Polynomial.X) : R[X] →ₐ[R] S) =
      IsScalarTower.toAlgHom R R[X] S := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X]
    rfl
  rw [Polynomial.eval_map, ← Polynomial.aeval_def]
  exact DFunLike.congr_fun h p

/-- When the inverted polynomial is a multiple of the first row polynomial,
the values of all row polynomials at the localized parameter are units. -/
theorem isUnit_localizedRows_eval {height : ℕ} (rows : RowPolynomials R height)
    (Δ : R[X]) [IsLocalization.Away Δ S] (hΔ : rows.polynomial 0 ∣ Δ) (i : ℕ) :
    IsUnit (((rows.map (algebraMap R S)).polynomial i).eval (algebraMap R[X] S Polynomial.X)) := by
  change IsUnit (((rows.polynomial i).map (algebraMap R S)).eval (algebraMap R[X] S Polynomial.X))
  rw [eval_map_eq_algebraMap]
  have hi : rows.polynomial i ∣ Δ := (rows.dvd_of_le (Nat.zero_le i)).trans hΔ
  apply isUnit_of_dvd_unit (map_dvd (algebraMap R[X] S) hi)
  exact IsLocalization.map_units S (⟨Δ, Submonoid.mem_powers Δ⟩ : Submonoid.powers Δ)

end QtSelection.Geometry.RowPolynomials
