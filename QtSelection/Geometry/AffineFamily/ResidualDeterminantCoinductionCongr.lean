import QtSelection.Geometry.AffineFamily.ResidualDeterminantCoinduction

/-!
# The coinduced determinant under an isomorphism of the ordered algebra
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

set_option quotPrecheck false
set_option hygiene false
local notation "L" => containmentKernel F G h
local notation "H" => Module.Dual R (⋀[R]^n (MvPolynomial σ R ⧸ F.ideal))
local notation "J" => Module.Dual R (⋀[R]^(n + 1) (MvPolynomial σ R ⧸ G.ideal))
set_option hygiene true

variable {σ R A B : Type*} [CommRing R]
  [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A]
  [CommRing B] [Algebra R B] [Module.Finite R B] [Module.Projective R B]
  {n : ℕ} (F : AffineFamily σ R n) (G : AffineFamily σ R (n + 1)) (h : G.ideal ≤ F.ideal)

/-- The larger coinduced determinant has the same evaluation in two
presentations of the ordered algebra when the smaller determinant does. -/
theorem containmentDeterminantCoinducedEquiv_algebraCongr_eval
    (i : A ≃ₐ[R] B) (e : (A ⊗[R] H) ≃ₗ[A] Canonical.affineAlgebraDual R A)
    (e' : (B ⊗[R] H) ≃ₗ[B] Canonical.affineAlgebraDual R B)
    (he : ∀ (ℓ : H) (a : A), (e' ((1 : B) ⊗ₜ[R] ℓ)).eval (i a) =
      (e ((1 : A) ⊗ₜ[R] ℓ)).eval a)
    (a b : A) (d : J) (η : Module.Dual R L) (ℓ : H)
    (hd : containmentDeterminantDualEquiv F G h d = η ⊗ₜ[R] ℓ) :
    (containmentDeterminantCoinducedEquiv F G h B e' (i a ⊗ₜ[R] d)).eval (i b) =
      (containmentDeterminantCoinducedEquiv F G h A e (a ⊗ₜ[R] d)).eval b := by
  rw [containmentDeterminantCoinducedEquiv_eval_tmul F G h B e' (i a) (i b) d η ℓ hd,
    containmentDeterminantCoinducedEquiv_eval_tmul F G h A e a b d η ℓ hd, ← map_mul i, he]

end QtSelection.Geometry.AffineFamily
