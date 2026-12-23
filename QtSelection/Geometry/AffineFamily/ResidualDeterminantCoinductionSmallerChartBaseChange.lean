import QtSelection.Geometry.AffineFamily.ResidualDeterminantCoinductionFullBaseChange
import QtSelection.Geometry.AffineFamily.SmallerChartDeterminantCoefficientTower

/-!
# Changing the chart coefficients in the actual coinduced determinant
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
local notation "h'" => baseChange_ideal_le F G h (algebraMap R T)
local notation "L₀" => ⋀[B]^n (MvPolynomial σ B ⧸ F₀.ideal)
local notation "J" => ⋀[R]^(n + 1) (MvPolynomial σ R ⧸ G.ideal)
local notation "O" => R ⊗[B] C
local notation "O'" => T ⊗[B] C
local notation "f" => IsScalarTower.toAlgHom B R T
local notation "i" => Algebra.TensorProduct.map (f) (AlgHom.id B C)
set_option hygiene true

variable {σ B C R T : Type*} [CommRing B] [CommRing C] [CommRing R] [CommRing T]
  [Algebra B C] [Algebra B R] [Algebra B T] [Algebra R T] [IsScalarTower B R T]
  [Module.Finite B C] [Module.Projective B C]
  {n : ℕ} (F₀ : AffineFamily σ B n) (F : AffineFamily σ R n) (G : AffineFamily σ R (n + 1))
  (h : G.ideal ≤ F.ideal) (hF : F₀.baseChange (algebraMap B R) = F)

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private def coinducedChartCoeffTowerAlgHom : O →ₐ[R] O' :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom R R T) (AlgHom.id B C)

include hF in
theorem coinducedSmallerFamilyTower :
    F₀.baseChange (algebraMap B T) = F' := by
  rw [IsScalarTower.algebraMap_eq B R T, ← AffineFamily.baseChange_comp, hF]

/-- For an actual smaller ordered relative-dual map, extension of chart
coefficients preserves the complete larger coinduction evaluation. -/
theorem containmentDeterminantCoinducedEquiv_of_smaller_chart_coefficient
    [Module.Finite R O] [Module.Projective R O] [Module.Finite T O'] [Module.Projective T O']
    (e : (C ⊗[B] Dual B L₀) ≃ₗ[C] affineAlgebraDual B C)
    (θ : C →ₗ[B] L₀)
    (he : ∀ ℓ : Dual B L₀, ∀ c : C, (e ((1 : C) ⊗ₜ[B] ℓ)).eval c = ℓ (θ c))
    (a b : O) (d : Dual R J) :
    let hF' := coinducedSmallerFamilyTower (T := T) F₀ F hF
    let e₁ := containmentSmallerChartDualEquiv F F₀ hF e
    let e₂ := containmentSmallerChartDualEquiv (F') F₀ hF' e
    let w := (exteriorCoefficientMap_isBaseChange (familyQuotientCoefficientMap_isBaseChange T G) (n + 1)).toDual
    let u := (containmentKernelCoefficientMap_isBaseChange T F G h).toDual
    (containmentDeterminantCoinducedEquiv (F') (G') (h') (O') e₂ ((i) a ⊗ₜ[T] w d)).eval ((i) b) =
      u ((containmentDeterminantCoinducedEquiv F G h (O) e₁ (a ⊗ₜ[R] d)).eval b) := by
  dsimp only
  let hF' := coinducedSmallerFamilyTower (T := T) F₀ F hF
  let e₁ := containmentSmallerChartDualEquiv F F₀ hF e
  let e₂ := containmentSmallerChartDualEquiv (F') F₀ hF' e
  let q := coinducedChartCoeffTowerAlgHom (B := B) (C := C) (R := R) (T := T)
  have hQ : containmentSmallerChartQuotientCoefficientMap F (F') rfl =
      familyQuotientCoefficientMap (T := T) F := by
    apply LinearMap.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [containmentSmallerChartQuotientCoefficientMap_mk, familyQuotientCoefficientMap_mk]
  have hSm (ℓ : Dual R (⋀[R]^n (MvPolynomial σ R ⧸ F.ideal))) (x : O) :
      (e₂ ((1 : O') ⊗ₜ[T]
        (exteriorCoefficientMap_isBaseChange (familyQuotientCoefficientMap_isBaseChange T F) n).toDual ℓ)).eval
          (q x) = algebraMap R T ((e₁ ((1 : O) ⊗ₜ[R] ℓ)).eval x) := by
    let H₁ := containmentSmallerChartExteriorCoefficientMap_isBaseChange F (F') rfl
    let H₂ := exteriorCoefficientMap_isBaseChange (familyQuotientCoefficientMap_isBaseChange T F) n
    let u₁ := exteriorCoefficientMap (A := T) n (containmentSmallerChartQuotientCoefficientMap F (F') rfl)
    let u₂ := exteriorCoefficientMap (A := T) n (familyQuotientCoefficientMap (T := T) F)
    have hU : u₁ = u₂ := congrArg (exteriorCoefficientMap (A := T) n) hQ
    have hD : H₁.toDual ℓ = H₂.toDual ℓ := by
      apply H₂.algHom_ext
      intro z
      have h₀ : u₁ z = u₂ z := LinearMap.congr_fun hU z
      exact (congrArg (H₁.toDual ℓ) h₀.symm).trans
        ((H₁.toDual_comp_apply ℓ z).trans (H₂.toDual_comp_apply ℓ z).symm)
    have hT := containmentSmallerChartDualEquiv_coefficient_eval F₀ F (F') hF hF' rfl e θ he ℓ x
    change (e₂ ((1 : O') ⊗ₜ[T] H₁.toDual ℓ)).eval (q x) =
      algebraMap R T ((e₁ ((1 : O) ⊗ₜ[R] ℓ)).eval x) at hT
    rw [hD] at hT
    exact hT
  exact containmentDeterminantCoinducedEquiv_coefficient_eval_all F G h q e₁ e₂ hSm a b d

end QtSelection.Geometry.AffineFamily
