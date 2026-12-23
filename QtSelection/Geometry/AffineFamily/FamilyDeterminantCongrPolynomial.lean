import QtSelection.Geometry.AffineFamily.ResidualDeterminantCoinductionFamilyCongr

/-!
# Polynomial determinant evaluations under reclassification
-/

noncomputable section

open Module

namespace QtSelection.Geometry.AffineFamily

/-- A determinant functional and its transport have the same value on
the wedge of the same polynomial representatives in the two families. -/
theorem familyDeterminantDualCongr_ιMulti_polynomial
    {σ R : Type*} [CommRing R] {m : ℕ} (Q Q' : AffineFamily σ R m) (hQ : Q = Q')
    (ℓ : Dual R (⋀[R]^m (MvPolynomial σ R ⧸ Q.ideal))) (v : Fin m → MvPolynomial σ R) :
    familyDeterminantDualCongr Q Q' hQ ℓ
      (exteriorPower.ιMulti R m (fun i ↦ Ideal.Quotient.mk Q'.ideal (v i))) =
    ℓ (exteriorPower.ιMulti R m (fun i ↦ Ideal.Quotient.mk Q.ideal (v i))) := by
  cases hQ
  simp only [familyDeterminantDualCongr_refl, LinearMap.id_apply]

end QtSelection.Geometry.AffineFamily
