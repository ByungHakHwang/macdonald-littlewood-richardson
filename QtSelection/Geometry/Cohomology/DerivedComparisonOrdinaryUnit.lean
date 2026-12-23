import QtSelection.Geometry.Cohomology.StructureComparisonVanishing

/-!
# The ordinary structure unit from the derived comparison

A derived structure comparison gives the ordinary structure module
comparison by taking degree-zero homology on the injective resolution.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace QtSelection.Geometry.Cohomology

universe u z

variable {X Y : Scheme.{u}} [HasDerivedCategory.{z} X.Modules] [HasDerivedCategory.{z} Y.Modules]

/-- The degree-zero homology of the source of the canonical comparison. -/
def structureComparisonPlusSourceHomologyZeroIso :
    (DerivedCategory.Plus.homologyFunctor X.Modules 0).obj (derivedStructureModulePlus X) ≅
      structureModule X :=
  (DerivedCategory.homologyFunctorFactors X.Modules 0).app _ ≪≫
    structureComparisonSourceHomologyZeroIso X

/-- The degree-zero homology of the target of the canonical comparison. -/
def structureComparisonPlusTargetHomologyZeroIso (f : Y ⟶ X) :
    (DerivedCategory.Plus.homologyFunctor X.Modules 0).obj (structurePushforwardPlus f) ≅
      (Scheme.Modules.pushforward f).obj (structureModule Y) :=
  let I := injectiveResolution (structureModule Y)
  (DerivedCategory.homologyFunctor X.Modules 0).mapIso (structureDirectImagePlusIso f I) ≪≫
    (DerivedCategory.homologyFunctorFactors X.Modules 0).app _ ≪≫
    structureComparisonTargetHomologyZeroIso f I

set_option backward.isDefEq.respectTransparency false in
/-- Under the natural degree-zero identifications the bounded-below
comparison induces the ordinary structure unit. -/
theorem structurePushforwardComparisonPlus_homologyMap_zero (f : Y ⟶ X) :
    (structureComparisonPlusSourceHomologyZeroIso (X := X)).inv ≫
      (DerivedCategory.Plus.homologyFunctor X.Modules 0).map
        (structurePushforwardComparisonPlus f) ≫
      (structureComparisonPlusTargetHomologyZeroIso f).hom =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
  let I := injectiveResolution (structureModule Y)
  let L := (DerivedCategory.Plus.ι : DerivedCategory.Plus X.Modules ⥤ DerivedCategory X.Modules)
  let e := structureDirectImagePlusIso f I
  let H := DerivedCategory.homologyFunctor X.Modules 0
  let η := DerivedCategory.homologyFunctorFactors X.Modules 0
  let α := structureDirectImageComparisonComplex f I
  let s := structureComparisonSourceHomologyZeroIso X
  let t := structureComparisonTargetHomologyZeroIso f I
  have hφ : L.map (structurePushforwardComparisonPlus f) ≫ e.hom =
      structureDirectImageComparison f I := by
    rw [structurePushforwardComparisonPlus, Functor.map_preimage, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  change (s.inv ≫ η.inv.app _) ≫ H.map (L.map (structurePushforwardComparisonPlus f)) ≫
    (H.map e.hom ≫ η.hom.app _ ≫ t.hom) = _
  rw [Category.assoc, ← H.map_comp_assoc, hφ]
  have hη := η.hom.naturality_assoc α t.hom
  change H.map (structureDirectImageComparison f I) ≫ η.hom.app _ ≫ t.hom =
    η.hom.app _ ≫ homologyMap α 0 ≫ t.hom at hη
  rw [hη, Iso.inv_hom_id_app_assoc]
  exact structureDirectImageComparisonComplex_homologyMap_zero f I

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary structure comparison is an isomorphism if its canonical
derived comparison is an isomorphism. -/
theorem isIso_structureUnit_of_isIso_structurePushforwardComparisonPlus
    (f : Y ⟶ X) [IsIso (structurePushforwardComparisonPlus f)] :
    IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
  rw [← structurePushforwardComparisonPlus_homologyMap_zero f]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- In particular, the global structure section map is an isomorphism. -/
theorem isIso_appTop_of_isIso_structurePushforwardComparisonPlus
    (f : Y ⟶ X) [IsIso (structurePushforwardComparisonPlus f)] : IsIso f.appTop := by
  let ε : structureModule X ⟶ (Scheme.Modules.pushforward f).obj (structureModule Y) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have hε : IsIso ε := isIso_structureUnit_of_isIso_structurePushforwardComparisonPlus f
  have h := Scheme.Modules.Hom.isIso_iff_isIso_app.mp hε ⊤
  have hBij := ConcreteCategory.bijective_of_isIso (ε.app ⊤)
  exact (ConcreteCategory.isIso_iff_bijective f.appTop).2 hBij

end QtSelection.Geometry.Cohomology
