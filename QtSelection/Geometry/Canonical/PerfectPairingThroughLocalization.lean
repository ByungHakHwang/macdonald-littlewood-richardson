import QtSelection.Geometry.Canonical.AffineDualBaseChange

/-!
# Perfect multiplication pairings over a localized coefficient ring
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

open Column

universe u

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]

private theorem splittingProductPairing_comp_algEquiv {B : Type u} [CommRing B]
    [Algebra R B] (e : B ≃ₐ[R] A) (τ : B →ₗ[R] R)
    (hτ : Function.Bijective (splittingProductPairing τ)) :
    Function.Bijective (splittingProductPairing (τ.comp e.symm.toLinearMap)) := by
  let d : (B →ₗ[R] R) ≃ₗ[R] (A →ₗ[R] R) :=
    LinearEquiv.arrowCongr e.toLinearEquiv (LinearEquiv.refl R R)
  have he : ⇑(splittingProductPairing (τ.comp e.symm.toLinearMap)) =
      ⇑d ∘ ⇑(splittingProductPairing τ) ∘ ⇑e.symm := by
    funext x
    apply LinearMap.ext
    intro y
    simp only [d, splittingProductPairing_apply, LinearMap.comp_apply, Function.comp_apply,
      LinearEquiv.arrowCongr_apply, LinearEquiv.refl_apply, AlgEquiv.toLinearEquiv_symm,
      LinearEquiv.coe_coe]
    change τ (e.symm (x * y)) = τ (e.symm x * e.symm y)
    rw [map_mul]
  rw [he]
  exact d.bijective.comp (hτ.comp e.symm.bijective)

variable (C : Type u) [Field C] [Algebra R C]

/-- Triviality of the relative dual over the algebra obtained by localizing
the coefficient ring at a prime. -/
def HasLocalizedAffineDualLine (p : Ideal R) [p.IsPrime] : Prop :=
  let S := Localization.AtPrime p
  Nonempty ((S ⊗[R] A) ≃ₗ[S ⊗[R] A] affineAlgebraDual S (S ⊗[R] A))

/-- A perfect pairing over a localization through which a field-valued point
factors induces a perfect pairing on the algebra's fibre. -/
theorem exists_perfectPairing_of_localizedDual (p : Ideal R) [p.IsPrime]
    (hUnits : ∀ y : p.primeCompl, IsUnit (algebraMap R C y))
    [Module.Projective R A] [Module.Finite R A]
    (hDual : HasLocalizedAffineDualLine R A p) :
    ∃ τ : (C ⊗[R] A) →ₗ[C] C, Function.Bijective (splittingProductPairing τ) := by
  let S := Localization.AtPrime p
  let : Algebra S C := (IsLocalization.lift hUnits : S →+* C).toAlgebra
  let : IsScalarTower R S C := IsScalarTower.of_algebraMap_eq fun r ↦
    (IsLocalization.lift_eq hUnits r).symm
  let B := S ⊗[R] A
  let : Module.Projective S B := inferInstance
  let : Module.Finite S B := inferInstance
  obtain ⟨e⟩ := hDual
  let τ : B →ₗ[S] S := (e 1).eval
  have hτ : Function.Bijective (splittingProductPairing τ) :=
    splittingProductPairing_bijective_of_affineAlgebraDual_equiv S B e
  let σ := Module.Dual.baseChange C τ
  have hσ := Character.splittingProductPairing_bijective_baseChange_of_finite_projective C τ hτ
  let d := Algebra.TensorProduct.cancelBaseChange R S C C A
  exact ⟨σ.comp d.symm.toLinearMap, splittingProductPairing_comp_algEquiv C _ d σ hσ⟩

end QtSelection.Geometry.Canonical
