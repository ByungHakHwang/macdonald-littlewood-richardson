import QtSelection.Geometry.AffineFamily.ResidualDeterminantCoinductionCoefficient

/-!
# Coefficient extension of the entire coinduced determinant evaluation
-/

noncomputable section

open Module QtSelection.Algebra
open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

set_option quotPrecheck false

set_option hygiene false
local notation "F'" => F.baseChange (algebraMap R T)
local notation "G'" => G.baseChange (algebraMap R T)
local notation "h'" => baseChange_ideal_le F G h (algebraMap R T)
local notation "H" => Module.Dual R (⋀[R]^n (MvPolynomial σ R ⧸ F.ideal))
local notation "H'" => Module.Dual T (⋀[T]^n (MvPolynomial σ T ⧸ (F').ideal))
local notation "J" => Module.Dual R (⋀[R]^(n + 1) (MvPolynomial σ R ⧸ G.ideal))
local notation "u" => (containmentKernelCoefficientMap_isBaseChange T F G h).toDual
local notation "v" => (exteriorCoefficientMap_isBaseChange (familyQuotientCoefficientMap_isBaseChange T F) n).toDual
local notation "w" => (exteriorCoefficientMap_isBaseChange (familyQuotientCoefficientMap_isBaseChange T G) (n + 1)).toDual
set_option hygiene true

variable {σ R T A B : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A]
  [CommRing B] [Algebra R B] [Algebra T B] [Module.Finite T B] [Module.Projective T B]
  {n : ℕ} (F : AffineFamily σ R n) (G : AffineFamily σ R (n + 1)) (h : G.ideal ≤ F.ideal)

/-- Coefficient extension of the smaller determinant functional implies
the coinduction evaluation identity for every larger determinant functional. -/
theorem containmentDeterminantCoinducedEquiv_coefficient_eval_all
    (i : A →ₐ[R] B) (e : (A ⊗[R] H) ≃ₗ[A] Canonical.affineAlgebraDual R A)
    (e' : (B ⊗[T] H') ≃ₗ[B] Canonical.affineAlgebraDual T B)
    (he : ∀ (ℓ : H) (a : A), (e' ((1 : B) ⊗ₜ[T] v ℓ)).eval (i a) =
      algebraMap R T ((e ((1 : A) ⊗ₜ[R] ℓ)).eval a))
    (a b : A) (d : J) :
    (containmentDeterminantCoinducedEquiv F' G' h' B e' (i a ⊗ₜ[T] w d)).eval (i b) =
      u ((containmentDeterminantCoinducedEquiv F G h A e (a ⊗ₜ[R] d)).eval b) := by
  let D := containmentDeterminantDualEquiv F G h
  obtain ⟨z, rfl⟩ := D.symm.surjective d
  induction z using TensorProduct.inductionOn with
  | tmul η ℓ =>
    exact containmentDeterminantCoinducedEquiv_coefficient_eval F G h i e e' he a b _ η ℓ
      (D.apply_symm_apply (η ⊗ₜ[R] ℓ))
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, LinearMap.add_apply, hx, hy]

end QtSelection.Geometry.AffineFamily
