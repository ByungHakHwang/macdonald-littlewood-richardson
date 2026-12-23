import QtSelection.Algebra.ExteriorCoefficientTower
import QtSelection.Geometry.AffineFamily.SmallerChartDeterminantDualFunctional

/-!
# Scalar towers in the native smaller ordered determinant
-/

noncomputable section

open Module QtSelection.Algebra
open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

open Canonical

set_option maxHeartbeats 1650000

section Quotients

variable {σ S T : Type*} [CommRing S] [CommRing T] [Algebra S T] {n : ℕ}
  (F : AffineFamily σ S n) (G : AffineFamily σ T n)
  (h : F.baseChange (algebraMap S T) = G)

/-- The smaller-family coefficient comparison applies the scalar map
to a polynomial representative of the quotient element. -/
theorem containmentSmallerChartQuotientCoefficientMap_mk (p : MvPolynomial σ S) :
    containmentSmallerChartQuotientCoefficientMap F G h (Ideal.Quotient.mk F.ideal p) =
      Ideal.Quotient.mk G.ideal (MvPolynomial.map (algebraMap S T) p) := by
  unfold containmentSmallerChartQuotientCoefficientMap
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgEquiv.toLinearMap_apply,
    familyQuotientCoefficientMap_mk, Ideal.quotientEquivAlgOfEq_mk]

end Quotients

variable {σ B R T C : Type*} [CommRing B] [CommRing R] [CommRing T] [CommRing C]
  [Algebra B R] [Algebra B T] [Algebra R T] [IsScalarTower B R T] [Algebra B C]
  {n : ℕ} (F₀ : AffineFamily σ B n) (F : AffineFamily σ R n) (G : AffineFamily σ T n)
  (hF : F₀.baseChange (algebraMap B R) = F) (hG : F₀.baseChange (algebraMap B T) = G)
  (hf : F.baseChange (algebraMap R T) = G)

local notation "L₀" => ⋀[B]^n (MvPolynomial σ B ⧸ F₀.ideal)
local notation "L" => ⋀[R]^n (MvPolynomial σ R ⧸ F.ideal)
local notation "L'" => ⋀[T]^n (MvPolynomial σ T ⧸ G.ideal)

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Successive changes of coefficients on a classified quotient agree
with coefficient change along the composite homomorphism. -/
theorem containmentSmallerChartQuotientCoefficientMap_tower :
    (containmentSmallerChartQuotientCoefficientMap F G hf).restrictScalars B ∘ₗ
      containmentSmallerChartQuotientCoefficientMap F₀ F hF =
    containmentSmallerChartQuotientCoefficientMap F₀ G hG := by
  apply LinearMap.ext
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    containmentSmallerChartQuotientCoefficientMap_mk, MvPolynomial.map_map]
  rw [← IsScalarTower.algebraMap_eq B R T]

/-- The exterior map between smaller determinants is the scalar extension
map, for the actual reclassified family quotient. -/
theorem containmentSmallerChartExteriorCoefficientMap_isBaseChange :
    IsBaseChange T (exteriorCoefficientMap (A := T) n (containmentSmallerChartQuotientCoefficientMap F G hf)) :=
  IsBaseChange.of_equiv (containmentSmallerChartDeterminantEquiv F G hf)
    (containmentSmallerChartDeterminantEquiv_tmul_one F G hf)

private abbrev orderedCoefficientTower : (R ⊗[B] C) →ₐ[B] (T ⊗[B] C) :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom B R T) (AlgHom.id B C)

/-- The line-valued determinant functional on the smaller ordered algebra
is compatible with consecutive scalar extensions. -/
theorem containmentSmallerChartDeterminantFunctional_coefficient (θ : C →ₗ[B] L₀) (x : R ⊗[B] C) :
    containmentSmallerChartDeterminantEquiv F₀ G hG
        (θ.baseChange T (orderedCoefficientTower x)) =
      exteriorCoefficientMap (A := T) n (containmentSmallerChartQuotientCoefficientMap F G hf)
        (containmentSmallerChartDeterminantEquiv F₀ F hF (θ.baseChange R x)) := by
  let a := containmentSmallerChartDeterminantEquiv F₀ F hF
  let b := containmentSmallerChartDeterminantEquiv F₀ G hG
  let u := containmentSmallerChartQuotientCoefficientMap F₀ F hF
  let v := containmentSmallerChartQuotientCoefficientMap F G hf
  let q := exteriorCoefficientMap (A := T) n v
  let t : (R ⊗[B] C) →ₗ[B] (T ⊗[B] C) := (orderedCoefficientTower).toLinearMap
  let L₁ : (R ⊗[B] C) →ₗ[B] L' := (b.toLinearMap.comp (θ.baseChange T)).restrictScalars B ∘ₗ t
  let L₂ : (R ⊗[B] C) →ₗ[B] L' := (q.comp (a.toLinearMap.comp (θ.baseChange R))).restrictScalars B
  have hEq : L₁ = L₂ := by
    apply TensorProduct.ext'
    intro r c
    change b (θ.baseChange T (orderedCoefficientTower (r ⊗ₜ[B] c))) =
      q (a (θ.baseChange R (r ⊗ₜ[B] c)))
    rw [Algebra.TensorProduct.map_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    change b ((algebraMap R T r) ⊗ₜ[B] θ c) = q (a (r ⊗ₜ[B] θ c))
    have hr : r ⊗ₜ[B] θ c = r • ((1 : R) ⊗ₜ[B] θ c) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hs : (algebraMap R T r) ⊗ₜ[B] θ c = (algebraMap R T r) • ((1 : T) ⊗ₜ[B] θ c) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hr, hs, map_smul, map_smul, map_smul, IsScalarTower.algebraMap_smul T]
    have h₁ := containmentSmallerChartDeterminantEquiv_tmul_one F₀ G hG (θ c)
    have h₂ := containmentSmallerChartDeterminantEquiv_tmul_one F₀ F hF (θ c)
    have h₃ := exteriorCoefficientMap_tower (B := B) (R := R) (T := T) n u v (θ c)
    rw [containmentSmallerChartQuotientCoefficientMap_tower F₀ F G hF hG hf] at h₃
    exact congrArg (fun z : L' ↦ (algebraMap R T r) • z)
      (h₁.trans (h₃.symm.trans (congrArg q h₂.symm)))
  exact LinearMap.congr_fun hEq x

variable [Module.Projective B C] [Module.Finite B C]

/-- The actual smaller relative dual comparison commutes with extending
the nested chart coefficients. -/
theorem containmentSmallerChartDualEquiv_coefficient_eval
    (e : (C ⊗[B] Dual B L₀) ≃ₗ[C] affineAlgebraDual B C)
    (θ : C →ₗ[B] L₀)
    (he : ∀ ℓ : Dual B L₀, ∀ c : C, (e ((1 : C) ⊗ₜ[B] ℓ)).eval c = ℓ (θ c))
    (ℓ : Dual R L) (x : R ⊗[B] C) :
    let H := containmentSmallerChartExteriorCoefficientMap_isBaseChange F G hf
    (containmentSmallerChartDualEquiv G F₀ hG e ((1 : T ⊗[B] C) ⊗ₜ[T] H.toDual ℓ)).eval
        (orderedCoefficientTower x) =
      algebraMap R T ((containmentSmallerChartDualEquiv F F₀ hF e ((1 : R ⊗[B] C) ⊗ₜ[R] ℓ)).eval x) := by
  let H := containmentSmallerChartExteriorCoefficientMap_isBaseChange F G hf
  let z := containmentSmallerChartDeterminantEquiv F₀ F hF (θ.baseChange R x)
  have h₁ := containmentSmallerChartDualEquiv_eval_of_functional F₀ G hG e θ he
    (H.toDual ℓ) (orderedCoefficientTower x)
  have h₂ := containmentSmallerChartDeterminantFunctional_coefficient F₀ F G hF hG hf θ x
  have h₃ := H.toDual_comp_apply ℓ z
  have h₄ := containmentSmallerChartDualEquiv_eval_of_functional F₀ F hF e θ he ℓ x
  exact h₁.trans ((congrArg (H.toDual ℓ) h₂).trans (h₃.trans (congrArg (algebraMap R T) h₄.symm)))

end QtSelection.Geometry.AffineFamily
