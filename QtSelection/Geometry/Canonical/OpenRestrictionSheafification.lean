import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Open restriction of presheaves of modules
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsOpenImmersion i]

set_option backward.defeqAttrib.useBackward true in
/-- The ring map for restricting along an open immersion identifies the sections
on an open set with the sections on its image. -/
def schemePresheafRestrictSections : X.presheaf ⟶ i.opensFunctor.op ⋙ Y.presheaf where
  app U := (i.appIso U.unop).inv

/-- The section comparison as a morphism of presheaves of rings. -/
def schemePresheafRestrictRing : X.ringCatSheaf.obj ⟶ i.opensFunctor.op ⋙ Y.ringCatSheaf.obj :=
  Functor.whiskerRight (schemePresheafRestrictSections i) (forget₂ CommRingCat RingCat)

@[simp]
theorem schemePresheafRestrictRing_app (U : X.Opens) :
    (schemePresheafRestrictRing i).app (op U) = (forget₂ CommRingCat RingCat).map (i.appIso U).inv :=
  rfl

/-- Restrict a presheaf of modules along an open immersion. -/
def schemePresheafRestrict : Y.PresheafOfModules ⥤ X.PresheafOfModules :=
  PresheafOfModules.pushforward (schemePresheafRestrictRing i)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison map induced by restricting the sheafification unit. -/
def schemePresheafRestrictSheafificationHom (P : Y.PresheafOfModules) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
        ((schemePresheafRestrict i).obj P) ⟶
      (Scheme.Modules.restrictFunctor i).obj
        ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj P) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm
    ((schemePresheafRestrict i).map
      ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app P))

set_option backward.isDefEq.respectTransparency false in
private theorem schemePresheafRestrictSheafificationHom_toSheaf (P : Y.PresheafOfModules) :
    (SheafOfModules.toSheaf X.ringCatSheaf).map (schemePresheafRestrictSheafificationHom i P) =
      (i.opensFunctor.pushforwardContinuousSheafificationCompatibility Ab
        (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).hom.app P.presheaf := by
  apply CategoryTheory.Sheaf.hom_ext
  rw [Functor.pushforwardContinuousSheafificationCompatibility_hom_app_hom]
  apply sheafifyLift_unique
  have h := (PresheafOfModules.toPresheaf_map_sheafificationHomEquiv_def
    (𝟙 X.ringCatSheaf.obj) (schemePresheafRestrictSheafificationHom i P)).symm
  rw [schemePresheafRestrictSheafificationHom, Equiv.apply_symm_apply] at h
  change _ = Functor.whiskerLeft i.opensFunctor.op
    ((PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).map
      ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app P)) at h
  rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app] at h
  exact h

instance (P : Y.PresheafOfModules) : IsIso (schemePresheafRestrictSheafificationHom i P) := by
  have : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map
      (schemePresheafRestrictSheafificationHom i P)) := by
    rw [schemePresheafRestrictSheafificationHom_toSheaf]
    exact ((i.opensFunctor.pushforwardContinuousSheafificationCompatibility Ab
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).app P.presheaf).isIso_hom
  exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf X.ringCatSheaf)

/-- Sheafifying an open restriction agrees with restricting the associated sheaf. -/
def schemePresheafRestrictSheafificationIso (P : Y.PresheafOfModules) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
        ((schemePresheafRestrict i).obj P) ≅
      (Scheme.Modules.restrictFunctor i).obj
        ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj P) :=
  asIso (schemePresheafRestrictSheafificationHom i P)

end QtSelection.Geometry.Canonical
