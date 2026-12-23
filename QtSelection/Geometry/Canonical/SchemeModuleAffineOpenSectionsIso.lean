import QtSelection.Geometry.Canonical.AffineOverlapMorphismGluing
import QtSelection.Geometry.Canonical.ClosedImmersionAffinePushforwardEvaluation
import QtSelection.Geometry.Canonical.SchemeModuleSectionIdentities

/-!
# Isomorphisms from sections on an affine open
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)

local notation "RingU" => Γ(X, U)
local notation "j" => hU.fromSpec
local notation "a" => hU.isoSpec.hom
local notation "B" => (a) ''ᵁ (⊤ : U.toScheme.Opens)
local notation "I" => Scheme.Modules.restrictFunctor (a)
local notation "Sec[" M "]" => ModuleCat.of RingU Γ((M), U)

private theorem affineSpecChartTopImage : B = (⊤ : (Spec RingU).Opens) :=
  ((a).image_top_eq_opensRange).trans (Scheme.Hom.opensRange_of_isIso a)

private def restrictAffineOpenChartIso (M : X.Modules) :
    M.restrict U.ι ≅ (I).obj (M.restrict j) :=
  (Scheme.Modules.restrictFunctorCongr hU.isoSpec_hom_fromSpec).symm.app M ≪≫
    (Scheme.Modules.restrictFunctorComp a j).app M

private theorem restrictAffineOpenChartIso_hom_top (M : X.Modules) (m : Γ(M, U)) :
    (restrictAffineOpenChartIso hU M).hom.app ⊤
        (schemeModuleRestrictionTopSection U.ι M U.ι_image_top m) =
      (M.restrict j).presheaf.map (eqToHom (affineSpecChartTopImage hU)).op
        (schemeModuleRestrictionTopSection j M (schemeModuleFromSpec_image_top hU) m) := by
  let f := eqToHom (affineSpecChartTopImage hU)
  let W := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
  let W₁ := ((a) ≫ j) ''ᵁ (⊤ : U.toScheme.Opens)
  let W₂ := (j) ''ᵁ B
  let h₁ : W₁ = W := openImmersion_image_congr hU.isoSpec_hom_fromSpec ⊤
  let h₂ : W₂ = W₁ := (Scheme.Hom.comp_image a j ⊤).symm
  let p : op U ⟶ op W := (eqToHom U.ι_image_top).op
  let q : op W ⟶ op W₁ := (eqToHom h₁).op
  let r : op W₁ ⟶ op W₂ := (eqToHom h₂).op
  let s : op U ⟶ op ((j) ''ᵁ (⊤ : (Spec RingU).Opens)) := (eqToHom (schemeModuleFromSpec_image_top hU)).op
  let t : op ((j) ''ᵁ (⊤ : (Spec RingU).Opens)) ⟶ op W₂ := ((j).opensFunctor.map f).op
  change (restrictAffineOpenChartIso hU M).hom.app ⊤
      (M.presheaf.map (eqToHom U.ι_image_top).op m) =
    M.presheaf.map ((j).opensFunctor.map f).op
      (M.presheaf.map (eqToHom (schemeModuleFromSpec_image_top hU)).op m)
  simp only [restrictAffineOpenChartIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.restrictFunctorCongr_inv_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app, ConcreteCategory.comp_apply]
  change M.presheaf.map r (M.presheaf.map q (M.presheaf.map p m)) =
    M.presheaf.map t (M.presheaf.map s m)
  calc
    _ = M.presheaf.map ((p ≫ q) ≫ r) m := by rw [Functor.map_comp_apply, Functor.map_comp_apply]
    _ = M.presheaf.map (s ≫ t) m :=
      congrArg (fun k ↦ M.presheaf.map k m) (Subsingleton.elim _ _)
    _ = _ := Functor.map_comp_apply _ _ _ _

private theorem affineSpecTildeIso_inv_top (M : X.Modules) [M.IsQuasicoherent] (m : Γ(M, U)) :
    (quasicoherentRestrictFromSpecIsoTildeSections M hU).inv.app ⊤ (tilde.toOpen (Sec[M]) ⊤ m) =
      schemeModuleRestrictionTopSection j M (schemeModuleFromSpec_image_top hU) m := by
  refine (quasicoherentRestrictFromSpecIsoTildeSections_inv_toOpen M hU ⊤ m).trans ?_
  change _ = M.presheaf.map (eqToHom (schemeModuleFromSpec_image_top hU)).op m
  exact congrArg (fun t ↦ M.presheaf.map t m) (Subsingleton.elim _ _)

variable (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]

private def affineSpecSectionsIso (e : Sec[M] ≅ Sec[N]) : M.restrict j ≅ N.restrict j :=
  quasicoherentRestrictFromSpecIsoTildeSections M hU ≪≫ (tilde.functor RingU).mapIso e ≪≫
    (quasicoherentRestrictFromSpecIsoTildeSections N hU).symm

private theorem affineSpecSectionsIso_hom_top (e : Sec[M] ≅ Sec[N]) (m : Γ(M, U)) :
    (affineSpecSectionsIso hU M N e).hom.app ⊤
        (schemeModuleRestrictionTopSection j M (schemeModuleFromSpec_image_top hU) m) =
      schemeModuleRestrictionTopSection j N (schemeModuleFromSpec_image_top hU) (e.hom m) := by
  let eM := quasicoherentRestrictFromSpecIsoTildeSections M hU
  let eN := quasicoherentRestrictFromSpecIsoTildeSections N hU
  have hm : eM.hom.app ⊤ (schemeModuleRestrictionTopSection j M (schemeModuleFromSpec_image_top hU) m) =
      tilde.toOpen (Sec[M]) ⊤ m := by
    rw [← affineSpecTildeIso_inv_top hU M m]
    exact schemeModuleIso_hom_app_inv_app eM ⊤ _
  change eN.inv.app ⊤ ((tilde.map e.hom).app ⊤ (eM.hom.app ⊤
    (schemeModuleRestrictionTopSection j M (schemeModuleFromSpec_image_top hU) m))) = _
  exact (congrArg (fun t ↦ eN.inv.app ⊤ ((tilde.map e.hom).app ⊤ t)) hm).trans
    ((congrArg (eN.inv.app ⊤) (tilde_map_app_toOpen e.hom ⊤ m)).trans
      (affineSpecTildeIso_inv_top hU N (e.hom m)))

/-- A linear isomorphism on sections of an affine open induces an
isomorphism between the actual module restrictions to that open. -/
def schemeModuleAffineOpenSectionsIso (e : Sec[M] ≅ Sec[N]) : M.restrict U.ι ≅ N.restrict U.ι :=
  restrictAffineOpenChartIso hU M ≪≫ (I).mapIso (affineSpecSectionsIso hU M N e) ≪≫
    (restrictAffineOpenChartIso hU N).symm

/-- The hom of the restriction isomorphism acts on a normalized top
section by the given linear isomorphism. -/
theorem schemeModuleAffineOpenSectionsIso_hom_top (e : Sec[M] ≅ Sec[N]) (m : Γ(M, U)) :
    (schemeModuleAffineOpenSectionsIso hU M N e).hom.app ⊤
        (schemeModuleRestrictionTopSection U.ι M U.ι_image_top m) =
      schemeModuleRestrictionTopSection U.ι N U.ι_image_top (e.hom m) := by
  let r := restrictAffineOpenChartIso hU M
  let s := restrictAffineOpenChartIso hU N
  let C := affineSpecSectionsIso hU M N e
  let f := (eqToHom (affineSpecChartTopImage hU)).op
  have hs : Function.Injective (s.hom.app (⊤ : U.toScheme.Opens)) := by
    intro x y h
    exact (schemeModuleIso_hom_app_inv_app s.symm ⊤ x).symm.trans
      ((congrArg (s.inv.app ⊤) h).trans (schemeModuleIso_hom_app_inv_app s.symm ⊤ y))
  apply hs
  change s.hom.app ⊤ (s.inv.app ⊤ (((I).map C.hom).app ⊤
    (r.hom.app ⊤ (schemeModuleRestrictionTopSection U.ι M U.ι_image_top m)))) = _
  rw [schemeModuleIso_hom_app_inv_app, restrictAffineOpenChartIso_hom_top,
    restrictAffineOpenChartIso_hom_top]
  change C.hom.app B ((M.restrict j).val.map f
    (schemeModuleRestrictionTopSection j M (schemeModuleFromSpec_image_top hU) m)) =
    (N.restrict j).val.map f (schemeModuleRestrictionTopSection j N (schemeModuleFromSpec_image_top hU) (e.hom m))
  exact (PresheafOfModules.naturality_apply C.hom.val f _).trans
    (congrArg ((N.restrict j).val.map f) (affineSpecSectionsIso_hom_top hU M N e m))

/-- Evaluating the restriction isomorphism on the ambient affine open
recovers the original linear map with its original section scalars. -/
@[simp]
theorem schemeModuleAffineOpenSectionsIso_hom_onOpen (e : Sec[M] ≅ Sec[N]) :
    moduleMorphismOnOpen U (schemeModuleAffineOpenSectionsIso hU M N e).hom le_rfl = e.hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  let φ := (schemeModuleAffineOpenSectionsIso hU M N e).hom
  let W : X.Opens := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
  let h : W = U := U.ι_image_top
  let t := N.presheaf.map (eqToHom h).op
  apply (ConcreteCategory.bijective_of_isIso t).injective
  have hn := (moduleMorphismOnOpen_naturality U φ h.le le_rfl m).symm
  rw [show homOfLE h.le = eqToHom h from Subsingleton.elim _ _] at hn
  change t (moduleMorphismOnOpen U φ le_rfl m) = t (e.hom m)
  refine hn.trans ((moduleMorphismOnOpen_image U ⊤ φ h.le _).trans ?_)
  exact schemeModuleAffineOpenSectionsIso_hom_top hU M N e m

end QtSelection.Geometry.Canonical
