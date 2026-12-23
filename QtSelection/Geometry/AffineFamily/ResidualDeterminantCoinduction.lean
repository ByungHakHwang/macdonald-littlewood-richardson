import QtSelection.Geometry.AffineFamily.ResidualDeterminantDual
import QtSelection.Geometry.Canonical.AffineDualProjectionFormula

/-!
# Evaluation of the coinduction map for adjacent determinant lines
-/

noncomputable section

open Module QtSelection.Algebra
open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily


variable {σ R : Type*} [CommRing R] {n : ℕ}
  (F : AffineFamily σ R n) (G : AffineFamily σ R (n + 1)) (h : G.ideal ≤ F.ideal)
  (A : Type*) [CommRing A] [Algebra R A] [Module.Finite R A] [Module.Projective R A]

local notation "L" => containmentKernel F G h
local notation "W" => Module.Dual R L
local notation "H" => Module.Dual R (⋀[R]^n (MvPolynomial σ R ⧸ F.ideal))
local notation "J" => Module.Dual R (⋀[R]^(n + 1) (MvPolynomial σ R ⧸ G.ideal))

/-- The larger determinant dual is the coinduction of the residual dual
under the smaller relative dual identification. -/
def containmentDeterminantCoinducedEquiv (e : (A ⊗[R] H) ≃ₗ[A] Canonical.affineAlgebraDual R A) :
    (A ⊗[R] J) ≃ₗ[A] Canonical.AffineCoinduced R A W :=
  (containmentDeterminantDualEquiv_of_orderedDual F G h A e).trans
    (Canonical.affineDualProjectionCoinducedEquiv R A W)

/-- On a decomposable determinant dual, the comparison evaluates by the
smaller determinant's coinduced functional on multiplication in the ordered algebra. -/
theorem containmentDeterminantCoinducedEquiv_eval_tmul
    (e : (A ⊗[R] H) ≃ₗ[A] Canonical.affineAlgebraDual R A)
    (a b : A) (d : J) (η : W) (ℓ : H)
    (hd : containmentDeterminantDualEquiv F G h d = η ⊗ₜ[R] ℓ) :
    (containmentDeterminantCoinducedEquiv F G h A e (a ⊗ₜ[R] d)).eval b =
      ((e ((1 : A) ⊗ₜ[R] ℓ)).eval (a * b) : R) • η := by
  simp only [containmentDeterminantCoinducedEquiv, containmentDeterminantDualEquiv_of_orderedDual,
    LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, hd,
    TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, Canonical.affineDualProjectionCoinducedEquiv_tmul_eval]

end QtSelection.Geometry.AffineFamily
