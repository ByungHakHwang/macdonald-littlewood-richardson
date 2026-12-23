import QtSelection.Geometry.AffineFamily.ResidualDeterminantCoinductionFamilyCongr

/-!
# Reclassification of a coefficient-extended ordered determinant
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

open Canonical MonomialChart.Atlas


variable {σ B C T : Type*} [CommRing B] [CommRing C] [CommRing T]
  [Algebra B C] [Algebra B T] [Module.Projective B C] [Module.Finite B C]
  {n : ℕ} (F₀ : AffineFamily σ B n) (F₁ F₂ : AffineFamily σ T n)
  (h₁ : F₀.baseChange (algebraMap B T) = F₁) (h₂ : F₀.baseChange (algebraMap B T) = F₂)
  (hF : F₁ = F₂)


attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Determinant functionals transport along composable family equalities. -/
theorem familyDeterminantDualCongr_trans_apply
    {σ R : Type*} [CommRing R] {m : ℕ} {Q₁ Q₂ Q₃ : AffineFamily σ R m}
    (h₁₂ : Q₁ = Q₂) (h₂₃ : Q₂ = Q₃)
    (ℓ : Dual R (⋀[R]^m (MvPolynomial σ R ⧸ Q₁.ideal))) :
    familyDeterminantDualCongr Q₂ Q₃ h₂₃ (familyDeterminantDualCongr Q₁ Q₂ h₁₂ ℓ) =
      familyDeterminantDualCongr Q₁ Q₃ (h₁₂.trans h₂₃) ℓ := by
  cases h₁₂
  cases h₂₃
  simp only [familyDeterminantDualCongr_refl, LinearMap.id_apply]

end QtSelection.Geometry.AffineFamily

namespace QtSelection.Geometry.MonomialChart.Atlas

end QtSelection.Geometry.MonomialChart.Atlas
