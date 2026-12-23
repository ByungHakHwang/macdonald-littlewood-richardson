import QtSelection.Geometry.AffineFamily.FamilyDeterminantCoefficientOfEq
import QtSelection.Geometry.AffineFamily.ResidualDeterminantCoinductionSmallerChartBaseChange
import QtSelection.Geometry.AffineFamily.ResidualKernelCongruence

/-!
# Coefficient extension into prescribed embedded families
-/

noncomputable section

open Module QtSelection.Algebra
open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

open Canonical

set_option maxRecDepth 2800

set_option quotPrecheck false
set_option hygiene false
local notation "F'" => F.baseChange (algebraMap R T)
local notation "G'" => G.baseChange (algebraMap R T)
local notation "L₀" => ⋀[B]^n (MvPolynomial σ B ⧸ F₀.ideal)
local notation "J" => ⋀[R]^(n + 1) (MvPolynomial σ R ⧸ G.ideal)
local notation "O" => R ⊗[B] C
local notation "O'" => T ⊗[B] C
local notation "i" => Algebra.TensorProduct.map (IsScalarTower.toAlgHom B R T) (AlgHom.id B C)
set_option hygiene true

variable {σ B C R T : Type*} [CommRing B] [CommRing C] [CommRing R] [CommRing T]
  [Algebra B C] [Algebra B R] [Algebra B T] [Algebra R T] [IsScalarTower B R T]
  {n : ℕ} (F₀ : AffineFamily σ B n) (F : AffineFamily σ R n) (G : AffineFamily σ R (n + 1))
  (h : G.ideal ≤ F.ideal) (hF : F₀.baseChange (algebraMap B R) = F)

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Extending the smaller relative dual into independently classified
families gives the scalar-extended larger coinduction evaluation. -/
theorem containmentDeterminantCoinducedEquiv_reclassified_smaller_chart_coefficient
    [Module.Finite B C] [Module.Projective B C]
    [Module.Finite R O] [Module.Projective R O] [Module.Finite T O'] [Module.Projective T O']
    (F_T : AffineFamily σ T n) (G_T : AffineFamily σ T (n + 1))
    (hFT : F' = F_T) (hFT₀ : F₀.baseChange (algebraMap B T) = F_T)
    (hGT : G' = G_T) (cT : G_T.ideal ≤ F_T.ideal)
    (e : (C ⊗[B] Dual B L₀) ≃ₗ[C] affineAlgebraDual B C) (θ : C →ₗ[B] L₀)
    (he : ∀ (ℓ : Dual B L₀) (c : C), (e ((1 : C) ⊗ₜ[B] ℓ)).eval c = ℓ (θ c))
    (a b : O) (d : Dual R J) :
    let e₁ := containmentSmallerChartDualEquiv F F₀ hF e
    let e₂ := containmentSmallerChartDualEquiv F_T F₀ hFT₀ e
    let v := (familyDeterminantCoefficientMapOfEq_isBaseChange G G_T hGT).toDual
    let u := (containmentKernelCoefficientMapOfEq_isBaseChange h cT hFT hGT).toDual
    (containmentDeterminantCoinducedEquiv F_T G_T cT (O') e₂ ((i) a ⊗ₜ[T] v d)).eval ((i) b) =
      u ((containmentDeterminantCoinducedEquiv F G h (O) e₁ (a ⊗ₜ[R] d)).eval b) := by
  cases hFT
  cases hGT
  exact containmentDeterminantCoinducedEquiv_of_smaller_chart_coefficient (T := T) F₀ F G h hF e θ he a b d

end QtSelection.Geometry.AffineFamily
