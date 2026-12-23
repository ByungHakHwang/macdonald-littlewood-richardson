import QtSelection.Geometry.AffineFamily.ResidualDeterminantCoinductionCongr

/-!
# The full coinduced determinant under an ordered algebra comparison
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

set_option quotPrecheck false
set_option hygiene false
local notation "H" => Module.Dual R (⋀[R]^n (MvPolynomial σ R ⧸ F.ideal))
local notation "J" => Module.Dual R (⋀[R]^(n + 1) (MvPolynomial σ R ⧸ G.ideal))
set_option hygiene true

variable {σ R A B : Type*} [CommRing R]
  [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A]
  [CommRing B] [Algebra R B] [Module.Finite R B] [Module.Projective R B]
  {n : ℕ} (F : AffineFamily σ R n) (G : AffineFamily σ R (n + 1)) (h : G.ideal ≤ F.ideal)

/-- On every determinant functional, changing the ordered algebra
presentation preserves the coinduced evaluation if it preserves the
smaller determinant evaluation. -/
theorem containmentDeterminantCoinducedEquiv_algebraCongr_eval_all
    (i : A ≃ₐ[R] B) (e : (A ⊗[R] H) ≃ₗ[A] Canonical.affineAlgebraDual R A)
    (e' : (B ⊗[R] H) ≃ₗ[B] Canonical.affineAlgebraDual R B)
    (he : ∀ (ℓ : H) (a : A), (e' ((1 : B) ⊗ₜ[R] ℓ)).eval (i a) =
      (e ((1 : A) ⊗ₜ[R] ℓ)).eval a)
    (a b : A) (d : J) :
    (containmentDeterminantCoinducedEquiv F G h B e' (i a ⊗ₜ[R] d)).eval (i b) =
      (containmentDeterminantCoinducedEquiv F G h A e (a ⊗ₜ[R] d)).eval b := by
  let D := containmentDeterminantDualEquiv F G h
  obtain ⟨z, rfl⟩ := D.symm.surjective d
  induction z using TensorProduct.inductionOn with
  | tmul η ℓ =>
    exact containmentDeterminantCoinducedEquiv_algebraCongr_eval F G h i e e' he a b _ η ℓ
      (D.apply_symm_apply (η ⊗ₜ[R] ℓ))
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, LinearMap.add_apply, hx, hy]

end QtSelection.Geometry.AffineFamily
