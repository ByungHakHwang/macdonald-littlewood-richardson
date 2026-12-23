import QtSelection.Geometry.Canonical.SchemeModuleNativeStalk
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Exactness of the native scheme-module stalk functor
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false in
private instance schemeModulesToSheaf_preservesFiniteColimits (X : Scheme.{u}) :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{u} X.ringCatSheaf) where
  preservesFiniteColimits J _ _ := by
    refine ⟨?_⟩
    intro D
    let H := SheafOfModules.forget.{u} X.ringCatSheaf
    let G := PresheafOfModules.sheafification.{u} (𝟙 X.ringCatSheaf.obj)
    let F := SheafOfModules.toSheaf.{u} X.ringCatSheaf
    let D₀ := D ⋙ H
    let e : (D ⋙ H) ⋙ G ≅ D := (Functor.associator D H G) ≪≫
      Functor.isoWhiskerLeft D (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit) ≪≫
      D.rightUnitor
    let _ : PreservesColimit D₀ (G ⋙ F) := preservesColimit_of_natIso D₀
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 X.ringCatSheaf.obj)).symm
    have h₀ := isColimitOfPreserves G (colimit.isColimit D₀)
    have h₁ : IsColimit (F.mapCocone (G.mapCocone (colimit.cocone D₀))) :=
      isColimitOfPreserves (G ⋙ F) (colimit.isColimit D₀)
    let _ : PreservesColimit ((D ⋙ H) ⋙ G) F := preservesColimit_of_preserves_colimit_cocone h₀ h₁
    exact preservesColimit_of_iso_diagram F e

set_option backward.isDefEq.respectTransparency false in
private def schemeModuleStalkUnderlyingIso (X : Scheme.{u}) (x : X) :
    schemeModuleStalkFunctor X x ⋙ forget₂ (ModuleCat.{u} (X.presheaf.stalk x)) Ab.{u} ≅
      (SheafOfModules.toSheaf.{u} X.ringCatSheaf : X.Modules ⥤ TopCat.Sheaf Ab.{u} X) ⋙
        (TopCat.Sheaf.forget Ab.{u} X ⋙ TopCat.Presheaf.stalkFunctor (X := (X : TopCat.{u})) Ab.{u} x) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro M N f
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro y
    rfl)

set_option backward.isDefEq.respectTransparency false in
instance (X : Scheme.{u}) (x : X) : PreservesFiniteLimits (schemeModuleStalkFunctor X x) := by
  let U := forget₂ (ModuleCat.{u} (X.presheaf.stalk x)) Ab
  let F := SheafOfModules.toSheaf.{u} X.ringCatSheaf
  let G := TopCat.Sheaf.forget Ab.{u} (X : TopCat.{u}) ⋙
    TopCat.Presheaf.stalkFunctor (X := (X : TopCat.{u})) Ab.{u} x
  let _ : PreservesFiniteLimits G := inferInstanceAs (PreservesFiniteLimits
    (TopCat.Sheaf.forget Ab.{u} (X : TopCat.{u}) ⋙
      TopCat.Presheaf.stalkFunctor (X := (X : TopCat.{u})) Ab.{u} x))
  let _ : PreservesFiniteLimits (F ⋙ G) := comp_preservesFiniteLimits F G
  let _ : PreservesFiniteLimits (schemeModuleStalkFunctor X x ⋙ U) :=
    preservesFiniteLimits_of_natIso (schemeModuleStalkUnderlyingIso X x).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ U

set_option backward.isDefEq.respectTransparency false in
instance (X : Scheme.{u}) (x : X) : PreservesFiniteColimits (schemeModuleStalkFunctor X x) := by
  let U := forget₂ (ModuleCat.{u} (X.presheaf.stalk x)) Ab
  let F := SheafOfModules.toSheaf.{u} X.ringCatSheaf
  let G := TopCat.Sheaf.forget Ab.{u} (X : TopCat.{u}) ⋙
    TopCat.Presheaf.stalkFunctor (X := (X : TopCat.{u})) Ab.{u} x
  let _ : PreservesFiniteColimits G := inferInstanceAs (PreservesFiniteColimits
    (TopCat.Sheaf.forget Ab.{u} (X : TopCat.{u}) ⋙
      TopCat.Presheaf.stalkFunctor (X := (X : TopCat.{u})) Ab.{u} x))
  let _ : PreservesFiniteColimits (F ⋙ G) := comp_preservesFiniteColimits F G
  let _ : PreservesFiniteColimits (schemeModuleStalkFunctor X x ⋙ U) :=
    preservesFiniteColimits_of_natIso (schemeModuleStalkUnderlyingIso X x).symm
  exact preservesFiniteColimits_of_reflects_of_preserves _ U

end QtSelection.Geometry.Canonical
