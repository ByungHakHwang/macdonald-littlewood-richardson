import QtSelection.Geometry.Cohomology.DerivedComparisonOrdinaryUnit
import QtSelection.Geometry.Cohomology.DerivedSingleHomology
import QtSelection.Geometry.Cohomology.FlasqueDirectImage
import QtSelection.Geometry.Cohomology.StructureUnitOpenBasis

/-!
# Composition of the derived structure comparison

The direct image of an injective module is flasque. This allows derived
pushforwards of arbitrary composable scheme morphisms to be computed in
succession and preserves an isomorphism of the structure comparison.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace QtSelection.Geometry.Cohomology

universe u z

variable {Y X Z : Scheme.{u}}
  [HasDerivedCategory.{z} Y.Modules] [HasDerivedCategory.{z} X.Modules]
  [HasDerivedCategory.{z} Z.Modules]

set_option backward.isDefEq.respectTransparency false in
/-- Derived scheme pushforwards compose even when the first direct image
is only known to preserve flasque modules. -/
def derivedSchemePushforwardCompIso (f : Y ⟶ X) (g : X ⟶ Z) :
    (Scheme.Modules.pushforward (f ≫ g)).rightDerivedFunctorPlus ≅
      (Scheme.Modules.pushforward f).rightDerivedFunctorPlus ⋙
        (Scheme.Modules.pushforward g).rightDerivedFunctorPlus :=
  rightDerivedFunctorPlusIsoOfIso (Scheme.Modules.pushforwardComp f g).symm ≪≫
    rightDerivedFunctorPlusCompIsoOfUnit (Scheme.Modules.pushforward f) (Scheme.Modules.pushforward g)
      (fun K hK ↦ isIso_rightDerivedFunctorPlusUnit_app_of_flasque g _ (fun j ↦
        isFlasqueModule_pushforward f (K.obj.X j)
          (@isFlasqueModule_of_injective Y (K.obj.X j) (hK j))))

set_option backward.isDefEq.respectTransparency false in
/-- The actual structure section comparison is an isomorphism on every
open if the bounded-below comparison is an isomorphism. -/
theorem isIso_app_of_isIso_structurePushforwardComparisonPlus
    (f : Y ⟶ X) [IsIso (structurePushforwardComparisonPlus f)] (U : X.Opens) :
    IsIso (f.app U) := by
  let ε : structureModule X ⟶ (Scheme.Modules.pushforward f).obj (structureModule Y) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have hε : IsIso ε := isIso_structureUnit_of_isIso_structurePushforwardComparisonPlus f
  have hU := Scheme.Modules.Hom.isIso_iff_isIso_app.mp hε U
  exact (ConcreteCategory.isIso_iff_bijective (f.app U)).2
    (ConcreteCategory.bijective_of_isIso (ε.app U))

set_option backward.isDefEq.respectTransparency false in
/-- Isomorphisms of the canonical derived structure comparison are closed
under composition. -/
theorem isIso_structurePushforwardComparisonPlus_comp (f : Y ⟶ X) (g : X ⟶ Z)
    [IsIso (structurePushforwardComparisonPlus f)] [IsIso (structurePushforwardComparisonPlus g)] :
    IsIso (structurePushforwardComparisonPlus (f ≫ g)) := by
  apply isIso_structurePushforwardComparisonPlus_of_higherVanishing
  · apply isIso_structureUnit_of_cofinal_appIso
    intro U x hx
    refine ⟨U, hx, le_rfl, ?_⟩
    have := isIso_app_of_isIso_structurePushforwardComparisonPlus g U
    have := isIso_app_of_isIso_structurePushforwardComparisonPlus f (g ⁻¹ᵁ U)
    rw [Scheme.Hom.comp_app]
    infer_instance
  · intro j hj
    let G := Scheme.Modules.pushforward g
    let P := Scheme.Modules.pushforward (f ≫ g)
    let e : structurePushforwardPlus (f ≫ g) ≅ derivedStructureModulePlus Z :=
      (derivedSchemePushforwardCompIso f g).app (derivedStructureModulePlus Y) ≪≫
      G.rightDerivedFunctorPlus.mapIso (asIso (structurePushforwardComparisonPlus f)).symm ≪≫
      (asIso (structurePushforwardComparisonPlus g)).symm
    let H := DerivedCategory.Plus.homologyFunctor Z.Modules (j : ℤ)
    have h₀ : IsZero (H.obj (derivedStructureModulePlus Z)) :=
      (isZero_single_obj_homology (ComplexShape.up ℤ) 0 (structureModule Z) (j : ℤ)
        (by omega)).of_iso ((DerivedCategory.homologyFunctorFactors Z.Modules (j : ℤ)).app _)
    exact h₀.of_iso ((rightDerivedFunctorPlusSingleHomologyIso P _ j).symm ≪≫ H.mapIso e)

end QtSelection.Geometry.Cohomology
