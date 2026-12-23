import QtSelection.Geometry.Canonical.SchemeModuleDualHom

/-!
# Evaluation of internal Hom over affine opens
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

/-- Restriction along an isomorphism of schemes is an equivalence on the
categories of their module sheaves. -/
def schemeModulesRestrictEquivOfIso {Y X : Scheme.{u}} (e : Y ≅ X) : X.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.restrictFunctor e.hom) (Scheme.Modules.restrictFunctor e.inv)
    ((Scheme.Modules.restrictFunctorId (X := X)).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr e.inv_hom_id).symm ≪≫
      Scheme.Modules.restrictFunctorComp e.inv e.hom)
    ((Scheme.Modules.restrictFunctorComp e.hom e.inv).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.hom_inv_id ≪≫ Scheme.Modules.restrictFunctorId (X := Y))

private theorem affineHomTopComponent_bijective {Y : Scheme.{u}} [IsAffine Y] (M N : Y.Modules)
    [M.IsQuasicoherent] : Function.Bijective (fun f : M ⟶ N ↦ f.val.app (op ⊤)) := by
  let e := Y.isoSpec.symm
  let a := e.hom
  let V := a ''ᵁ ⊤
  have hV : V = ⊤ := a.image_top_eq_opensRange.trans (Scheme.Hom.opensRange_of_isIso a)
  let Q := schemeModulesRestrictEquivOfIso e
  let G := Q.functor
  let S := ModuleCat.restrictScalars (a.appIso ⊤).inv.hom
  have hG : Function.Bijective (fun f : M ⟶ N ↦ (Scheme.Modules.restrictFunctor a).map f) :=
    ⟨G.map_injective, G.map_surjective⟩
  have hComp := (specModuleSectionMap_bijective (M.restrict a) (N.restrict a)).comp hG
  have hImg : Function.Bijective (fun f : M ⟶ N ↦ f.val.app (op V)) := by
    constructor
    · intro f g h
      exact hComp.1 (congrArg S.map h)
    · intro g
      obtain ⟨f, hf⟩ := hComp.2 (S.map g)
      exact ⟨f, S.map_injective hf⟩
  exact hV ▸ hImg

/-- On any affine open of a scheme, evaluating an internal Hom section
gives all maps of section modules when the source is quasicoherent. -/
def schemeModuleInternalHomAffineOpenEquiv {X : Scheme.{u}} (M N : X.Modules)
    [M.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U) :
    Γ(schemeModuleInternalHom M N, U) ≃ₗ[Γ(X, U)] (Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)) := by
  apply LinearEquiv.ofBijective (schemeModuleInternalHomSectionEval M N U)
  let _ : IsAffine (U : Scheme.{u}) := hU
  let V := U.ι ''ᵁ ⊤
  have hV : V = U := U.ι.image_top_eq_opensRange.trans (Scheme.Opens.opensRange_ι U)
  let e := schemeModuleInternalHomSectionsRestrictEquiv M N U
  let T := ModuleCat.restrictScalars (U.ι.appIso ⊤).inv.hom
  have hComp := (affineHomTopComponent_bijective (M.restrict U.ι) (N.restrict U.ι)).comp e.bijective
  let prop (W : X.Opens) : Prop := ∀ (h : W ≤ U),
    Function.Bijective (fun φ : Γ(schemeModuleInternalHom M N, U) ↦ φ.1 (homOfLE h).op)
  have hImage : prop V := by
    intro h
    have hApp (φ : Γ(schemeModuleInternalHom M N, U)) :
        (e φ).val.app (op ⊤) = T.map (ModuleCat.ofHom (φ.1 (homOfLE h).op)) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (moduleMorphismOnOpen_image U ⊤ (e φ) h x).symm.trans
        (schemeModuleInternalHomSectionsRestrictEquiv_apply U φ h x)
    constructor
    · intro φ ψ heq
      apply hComp.1
      exact (hApp φ).trans ((congrArg (fun f ↦ T.map (ModuleCat.ofHom f)) heq).trans (hApp ψ).symm)
    · intro g
      obtain ⟨φ, hf⟩ := hComp.2 (T.map (ModuleCat.ofHom g))
      exact ⟨φ, congrArg ModuleCat.Hom.hom (T.map_injective ((hApp φ).symm.trans hf))⟩
  let eval (φ : Γ(schemeModuleInternalHom M N, U)) : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) :=
    φ.1 (homOfLE (le_rfl : U ≤ U)).op
  have hEval : Function.Bijective eval := (show prop U from hV ▸ hImage) le_rfl
  have he : (schemeModuleInternalHomSectionEval M N U : Γ(schemeModuleInternalHom M N, U) → _) = eval := by
    funext φ
    change φ.1 (𝟙 (op U)) = φ.1 (homOfLE (le_rfl : U ≤ U)).op
    exact congrArg (fun f : op U ⟶ op U ↦ φ.1 f) (Subsingleton.elim _ _)
  exact he.symm ▸ hEval

@[simp] theorem schemeModuleInternalHomAffineOpenEquiv_apply {X : Scheme.{u}}
    (M N : X.Modules) [M.IsQuasicoherent] (U : X.Opens) (hU : IsAffineOpen U)
    (φ : Γ(schemeModuleInternalHom M N, U)) :
    schemeModuleInternalHomAffineOpenEquiv M N U hU φ = schemeModuleInternalHomSectionEval M N U φ := rfl

end QtSelection.Geometry.Canonical
