import QtSelection.Geometry.Canonical.SchemeModuleAffineSectionsStalk
import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenPullbackUnit
import QtSelection.Geometry.Canonical.SchemeModuleNativeStalkOpenRestriction

/-!
# The affine section germ into an ambient native stalk
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (y : PrimeSpectrum Γ(X, U))

local notation "R" => Γ(X, U)
local notation "j" => hU.fromSpec
local notation "S₀" => (Spec Γ(X, U)).presheaf.stalk y
local notation "S₁" => X.presheaf.stalk (hU.fromSpec y)

/-- A point of the affine section spectrum belongs to the original affine open. -/
theorem schemeModuleAffineOpenStalkPointMem : j y ∈ U := by
  exact (congrArg (fun W : X.Opens ↦ j y ∈ W) hU.opensRange_fromSpec).mp ⟨y, rfl⟩

/-- The affine section ring acts on the original scheme stalk by its germ. -/
abbrev schemeModuleAffineOpenStalkAlgebra : Algebra R S₁ :=
  X.presheaf.algebra_section_stalk ⟨j y, schemeModuleAffineOpenStalkPointMem hU y⟩

local instance affineOpenStalkGermAlgebra : Algebra R S₁ := schemeModuleAffineOpenStalkAlgebra hU y

/-- The open-immersion ring isomorphism on stalks commutes with the
section-ring maps that send an actual affine function to its germ. -/
def schemeModuleAffineOpenStalkRingAlgEquiv : S₀ ≃ₐ[R] S₁ := by
  let e : S₁ ≃+* S₀ := schemeOpenImmersionStalkRingEquiv j y
  refine { __ := e.symm, commutes' := fun r ↦ ?_ }
  apply e.injective
  change e (e.symm (algebraMap R S₀ r)) = (j).stalkMap y
    (X.presheaf.germ U (j y) (schemeModuleAffineOpenStalkPointMem hU y) r)
  rw [RingEquiv.apply_symm_apply, (j).germ_stalkMap_apply, hU.fromSpec_app_self]
  change algebraMap R S₀ r = (Spec R).presheaf.germ (j ⁻¹ᵁ U) y
    (schemeModuleAffineOpenStalkPointMem hU y) ((Spec R).presheaf.map (eqToHom hU.fromSpec_preimage_self).op
      ((Scheme.ΓSpecIso R).inv r))
  rw [(Spec R).presheaf.germ_res_apply]
  rfl

variable (M : X.Modules)

local instance affineOpenStalkGermModule : Module R (schemeModuleStalk M (j y)) := Module.compHom _ (algebraMap R S₁)
local instance affineOpenStalkGermTower : IsScalarTower R S₁ (schemeModuleStalk M (j y)) := IsScalarTower.of_compHom _ _ _

/-- A section on an affine open maps linearly to its native ambient germ. -/
def schemeModuleAffineOpenGerm : Γ(M, U) →ₗ[R] schemeModuleStalk M (j y) :=
  { toFun := schemeModuleStalkGerm M (j y) U (schemeModuleAffineOpenStalkPointMem hU y)
    map_add' := fun a b ↦ map_add (schemeModuleStalkGerm M (j y) U (schemeModuleAffineOpenStalkPointMem hU y)) a b
    map_smul' := fun r m ↦ schemeModuleStalk_germ_smul M (j y) U (schemeModuleAffineOpenStalkPointMem hU y) r m }

private theorem schemeModuleAffineOpenGerm_eq_restrictGerm (m : Γ(M, U)) :
    schemeModuleRestrictStalkEquiv j M y
      (schemeModuleStalkGerm (M.restrict j) y ⊤ trivial ((schemeModuleFromSpecTopSectionEquiv M hU).symm m)) =
    schemeModuleAffineOpenGerm hU y M m := by
  rw [schemeModuleRestrictStalkEquiv_germ, schemeModuleFromSpecTopSectionEquiv_symm_apply]
  let h : j ''ᵁ (⊤ : (Spec R).Opens) = U := (Scheme.Hom.image_top_eq_opensRange j).trans hU.opensRange_fromSpec
  change M.presheaf.germ (j ''ᵁ (⊤ : (Spec R).Opens)) (j y) _
    (M.presheaf.map (eqToHom h).op m) = _
  exact M.presheaf.germ_res_apply (eqToHom h) (j y) _ m

/-- The actual affine germ exhibits the native ambient stalk as scalar
extension, even when the ambient scheme is nonaffine. -/
theorem schemeModuleAffineOpenGerm_isBaseChange [M.IsQuasicoherent] :
    IsBaseChange S₁ (schemeModuleAffineOpenGerm hU y M) := by
  let e := schemeModuleAffineOpenStalkRingAlgEquiv hU y
  let W := M.restrict j
  let _ : W.IsQuasicoherent := inferInstanceAs (((Scheme.Modules.restrictFunctor j).obj M).IsQuasicoherent)
  let σ := schemeModuleFromSpecTopSectionEquiv M hU
  let τ := TensorProduct.congr e.symm.toLinearEquiv σ.symm
  let β := (schemeModuleAffineSectionsStalkIso y W).toLinearEquiv
  let γ := schemeModuleRestrictStalkEquiv j M y
  let l := schemeModuleAffineOpenGerm hU y M
  let q := l.liftBaseChange S₁
  have h : ⇑q = γ ∘ β ∘ τ := by
    funext z
    refine TensorProduct.inductionOn (motive := fun z ↦ q z = (γ ∘ β ∘ τ) z) z ?_ ?_
    · intro r m
      change r • l m = γ (β (τ (r ⊗ₜ[R] m)))
      rw [TensorProduct.congr_tmul]
      change r • l m = γ ((schemeModuleAffineSectionsStalkIso y W).hom (e.symm r ⊗ₜ[R] σ.symm m))
      rw [schemeModuleAffineSectionsStalkIso_hom_tmul, map_smulₛₗ]
      change r • l m = e (e.symm r) • γ (schemeModuleStalkGerm W y ⊤ trivial (σ.symm m))
      rw [e.apply_symm_apply, schemeModuleAffineOpenGerm_eq_restrictGerm]
    · intro p q hp hq
      simp only [Function.comp_apply, map_add, hp, hq]
  have hq : Function.Bijective q := h ▸ γ.bijective.comp (β.bijective.comp τ.bijective)
  apply IsBaseChange.of_equiv (LinearEquiv.ofBijective q hq)
  intro m
  exact LinearMap.liftBaseChange_one_tmul S₁ l m

end QtSelection.Geometry.Canonical
