import QtSelection.Geometry.Cohomology.OpenPushforwardBaseChange
import QtSelection.Geometry.Cohomology.OpenRestrictionInjective
import QtSelection.Geometry.Cohomology.SchemeOpenSupport

/-!
# Open base change for bounded-below derived direct image

An open restriction is exact and preserves injectives. The ordinary base
change isomorphism thus extends to the right derived functors.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace QtSelection.Geometry.Cohomology

universe u z

variable {X Y : Scheme.{u}} [HasDerivedCategory.{z} X.Modules] [HasDerivedCategory.{z} Y.Modules]

/-- Derived direct image commutes with restriction to an open in the base. -/
def derivedPushforwardRestrictIso (f : Y ⟶ X) (U : X.Opens)
    [HasDerivedCategory.{z} U.toScheme.Modules]
    [HasDerivedCategory.{z} (f ⁻¹ᵁ U).toScheme.Modules] :
    (Scheme.Modules.pushforward f).rightDerivedFunctorPlus ⋙
      (Scheme.Modules.restrictFunctor U.ι).rightDerivedFunctorPlus ≅
    (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).rightDerivedFunctorPlus ⋙
      (Scheme.Modules.pushforward (f ∣_ U)).rightDerivedFunctorPlus :=
  (rightDerivedFunctorPlusCompIsoOfExact (Scheme.Modules.pushforward f)
      (Scheme.Modules.restrictFunctor U.ι)).symm ≪≫
    rightDerivedFunctorPlusIsoOfIso (pushforwardRestrictIso f U) ≪≫
    rightDerivedFunctorPlusCompIso (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι)
      (Scheme.Modules.pushforward (f ∣_ U))

/-- Derived open restriction takes the structure module in degree zero to
the structure module of the open in degree zero. -/
def derivedRestrictionStructureIso (j : Y ⟶ X) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctor j).rightDerivedFunctorPlus.obj (derivedStructureModulePlus X) ≅
      derivedStructureModulePlus Y := by
  let F := Scheme.Modules.restrictFunctor j
  let K : CochainComplex.Plus X.Modules :=
    ⟨(single X.Modules (ComplexShape.up ℤ) 0).obj (structureModule X), 0, inferInstance⟩
  let L : CochainComplex.Plus Y.Modules :=
    ⟨(single Y.Modules (ComplexShape.up ℤ) 0).obj (structureModule Y), 0, inferInstance⟩
  have h : IsIso (F.rightDerivedFunctorPlusUnit.app K) :=
    isIso_rightDerivedFunctorPlusUnit_app_of_exact (Scheme.Modules.restrictFunctor j) K
  let e : (F.mapCochainComplexPlus.obj K).obj ≅ L.obj :=
    (singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app (structureModule X) ≪≫
      (single Y.Modules (ComplexShape.up ℤ) 0).mapIso (Scheme.Modules.restrictUnitIso j)
  exact (@asIso _ _ _ _ (F.rightDerivedFunctorPlusUnit.app K) h).symm ≪≫
    DerivedCategory.Plus.Q.mapIso ((CochainComplex.Plus.ι Y.Modules).preimageIso
      (X := F.mapCochainComplexPlus.obj K) (Y := L) e)

/-- On the structure sheaf, the base-change isomorphism identifies the
restriction of the direct image with that of the induced morphism. -/
def structurePushforwardRestrictIso (f : Y ⟶ X) (U : X.Opens)
    [HasDerivedCategory.{z} U.toScheme.Modules]
    [HasDerivedCategory.{z} (f ⁻¹ᵁ U).toScheme.Modules] :
    (Scheme.Modules.restrictFunctor U.ι).rightDerivedFunctorPlus.obj (structurePushforwardPlus f) ≅
      structurePushforwardPlus (f ∣_ U) :=
  (derivedPushforwardRestrictIso f U).app (derivedStructureModulePlus Y) ≪≫
    (Scheme.Modules.pushforward (f ∣_ U)).rightDerivedFunctorPlus.mapIso
      (derivedRestrictionStructureIso (f ⁻¹ᵁ U).ι)

end QtSelection.Geometry.Cohomology
