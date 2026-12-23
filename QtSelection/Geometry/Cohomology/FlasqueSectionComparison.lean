import QtSelection.Geometry.Cohomology.DerivedSingleHomology
import QtSelection.Geometry.Cohomology.FlasqueDirectImage
import QtSelection.Geometry.Cohomology.AffineCoverBound
import QtSelection.Geometry.Cohomology.SchemeOpenSupport

/-!
# Derived sections after a pushforward

Termwise flasque complexes compute derived sections. Since every scheme
pushforward preserves flasque modules, evaluating the derived pushforward
on an open computes the cohomology of its inverse image.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex Opposite TopologicalSpace

namespace QtSelection.Geometry.Cohomology

universe u z

variable {X Y : Scheme.{u}}

/-- The sections functor in the category of modules of a scheme. -/
def schemeSectionFunctor (U : X.Opens) : X.Modules ⥤ AddCommGrpCat.{u} :=
  secF X.ringCatSheaf U

instance schemeSectionFunctor_additive (U : X.Opens) : (schemeSectionFunctor U).Additive :=
  inferInstanceAs ((secF X.ringCatSheaf U).Additive)

private theorem acyclic_secF_of_flasque (U : X.Opens) (K : CochainComplex X.Modules ℤ)
    (hK : K.Acyclic) (m : ℤ) [K.IsStrictlyGE m] (hF : ∀ i, IsFlasqueModule (K.X i)) :
    (((schemeSectionFunctor U).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  let T := SheafOfModules.toSheaf.{u} X.ringCatSheaf
  let K' : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ := K
  let L : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X)) ℤ :=
    (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K'
  have hL : L.Acyclic := fun i ↦ ((K'.sc i).exact_map_iff_of_faithful T).mpr (hK i)
  have : L.IsStrictlyGE m := by
    constructor
    intro i hi
    exact T.map_isZero (isZero_X_of_isStrictlySupported K _ i hi)
  exact FlasqueComplex.acyclic_sections L hL m hF U

variable [HasDerivedCategory.{z} X.Modules] [HasDerivedCategory.{z} Y.Modules]
  [HasDerivedCategory.{z} (AddCommGrpCat.{u})]

/-- A termwise flasque bounded-below complex computes derived sections
over any open. -/
theorem isIso_rightDerivedSectionUnit_app_of_flasque (U : X.Opens)
    (K : CochainComplex.Plus X.Modules) (hK : ∀ i, IsFlasqueModule (K.obj.X i)) :
    IsIso ((schemeSectionFunctor U).rightDerivedFunctorPlusUnit.app K) :=
  isIso_rightDerivedFunctorPlusUnit_app_of_preserves_acyclic_flasque (schemeSectionFunctor U)
    (fun J m _ hJ hF ↦ acyclic_secF_of_flasque U J hJ m hF) K hK

/-- Derived sections on the inverse image of an open are the derived
sections of the derived pushforward on the open. -/
def derivedSectionPushforwardIso (f : Y ⟶ X) (U : X.Opens) :
    (schemeSectionFunctor (f ⁻¹ᵁ U)).rightDerivedFunctorPlus ≅
      (Scheme.Modules.pushforward f).rightDerivedFunctorPlus ⋙
        (schemeSectionFunctor U).rightDerivedFunctorPlus := by
  let G := schemeSectionFunctor U
  let F := Scheme.Modules.pushforward f
  let E := schemeSectionFunctor (f ⁻¹ᵁ U)
  let e : E ≅ F ⋙ G := by
    refine NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by rfl)
  exact rightDerivedFunctorPlusIsoOfIso e ≪≫
    rightDerivedFunctorPlusCompIsoOfUnit F G (fun K hK ↦
      isIso_rightDerivedSectionUnit_app_of_flasque U _ (fun i ↦
        isFlasqueModule_pushforward f (K.obj.X i)
          (@isFlasqueModule_of_injective Y (K.obj.X i) (hK i))))

/-- If the derived comparison of structure modules is an isomorphism,
every inverse image of an affine open has vanishing positive structure
cohomology. -/
theorem isZero_structureHgroup_preimage_of_isIso_structurePushforwardComparisonPlus
    (f : Y ⟶ X) (U : X.Opens) (hU : IsAffineOpen U)
    [IsIso (structurePushforwardComparisonPlus f)] (i : ℕ) (hi : 0 < i) :
    IsZero (Hgroup Y.ringCatSheaf (f ⁻¹ᵁ U) i (structureModule Y)) := by
  let F := schemeSectionFunctor (f ⁻¹ᵁ U)
  let G := schemeSectionFunctor U
  let H := DerivedCategory.Plus.homologyFunctor AddCommGrpCat (i : ℤ)
  let e : F.rightDerivedFunctorPlus.obj (derivedStructureModulePlus Y) ≅
      G.rightDerivedFunctorPlus.obj (derivedStructureModulePlus X) :=
    (derivedSectionPushforwardIso f U).app _ ≪≫
      G.rightDerivedFunctorPlus.mapIso (asIso (structurePushforwardComparisonPlus f)).symm
  let e' : Hgroup Y.ringCatSheaf (f ⁻¹ᵁ U) i (structureModule Y) ≅
      Hgroup X.ringCatSheaf U i (structureModule X) :=
    (rightDerivedFunctorPlusSingleHomologyIso F _ i).symm ≪≫ H.mapIso e ≪≫
      rightDerivedFunctorPlusSingleHomologyIso G _ i
  exact (isZero_structureHgroup_of_isAffineOpen U hU i hi).of_iso e'

end QtSelection.Geometry.Cohomology
