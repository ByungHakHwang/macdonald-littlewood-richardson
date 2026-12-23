import QtSelection.Geometry.Cohomology.OpenDerivedBaseChange

/-!
# Extending an isomorphism of derived structure-sheaf direct images

The restriction and pushforward adjunction supplies the natural square
between support triangles. Thus the extension criterion requires the
isomorphism on the open and the two cohomology bounds.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex

namespace QtSelection.Geometry.Cohomology

universe u z

variable {X Y : Scheme.{u}} [HasDerivedCategory.{z} X.Modules] [HasDerivedCategory.{z} Y.Modules]

/-- The unit from the identity to derived open restriction followed by
derived direct image. -/
def derivedOpenRestrictionUnit (j : Y ⟶ X) [IsOpenImmersion j] :
    𝟭 (DerivedCategory.Plus X.Modules) ⟶
      (Scheme.Modules.restrictFunctor j).rightDerivedFunctorPlus ⋙
        (Scheme.Modules.pushforward j).rightDerivedFunctorPlus :=
  (rightDerivedFunctorPlusIdentityIso X.Modules).inv ≫
    NatTrans.rightDerivedFunctorPlus (Scheme.Modules.restrictAdjunction j).unit ≫
    (rightDerivedFunctorPlusCompIso (Scheme.Modules.restrictFunctor j)
      (Scheme.Modules.pushforward j)).hom

/-- An open isomorphism of the canonical structure-sheaf comparison
extends if the support triangles vanish below `d+2` and the higher direct
images vanish above `d`. Naturality of the open unit gives the square. -/
theorem isIso_structurePushforwardComparisonPlus_of_openSupport (f : Y ⟶ X)
    (U : X.Opens) [HasDerivedCategory.{z} U.toScheme.Modules] (d : ℕ)
    {S T : DerivedCategory.Plus X.Modules}
    (a : S ⟶ derivedStructureModulePlus X) (a' : T ⟶ structurePushforwardPlus f)
    (c : ((Scheme.Modules.restrictFunctor U.ι).rightDerivedFunctorPlus ⋙
      (Scheme.Modules.pushforward U.ι).rightDerivedFunctorPlus).obj (derivedStructureModulePlus X) ⟶
      S⟦(1 : ℤ)⟧)
    (c' : ((Scheme.Modules.restrictFunctor U.ι).rightDerivedFunctorPlus ⋙
      (Scheme.Modules.pushforward U.ι).rightDerivedFunctorPlus).obj (structurePushforwardPlus f) ⟶
      T⟦(1 : ℤ)⟧)
    (hs : Triangle.mk a ((derivedOpenRestrictionUnit U.ι).app (derivedStructureModulePlus X)) c ∈
      distTriang _)
    (ht : Triangle.mk a' ((derivedOpenRestrictionUnit U.ι).app (structurePushforwardPlus f)) c' ∈
      distTriang _)
    [S.IsGE ((d : ℤ) + 2)] [T.IsGE ((d : ℤ) + 2)]
    [IsIso ((Scheme.Modules.restrictFunctor U.ι).rightDerivedFunctorPlus.map
      (structurePushforwardComparisonPlus f))]
    (hHigh : ∀ i > d, IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj
      (structureModule Y))) : IsIso (structurePushforwardComparisonPlus f) := by
  let I := (DerivedCategory.Plus.ι : DerivedCategory.Plus X.Modules ⥤ DerivedCategory X.Modules)
  let η := derivedOpenRestrictionUnit U.ι
  let φ := structurePushforwardComparisonPlus f
  let p := Triangle.mk a (η.app (derivedStructureModulePlus X)) c
  let q := Triangle.mk a' (η.app (structurePushforwardPlus f)) c'
  let J := (Scheme.Modules.restrictFunctor U.ι).rightDerivedFunctorPlus
  let P := (Scheme.Modules.pushforward U.ι).rightDerivedFunctorPlus
  have : IsIso (J.map φ) := inferInstanceAs (IsIso
    ((Scheme.Modules.restrictFunctor U.ι).rightDerivedFunctorPlus.map (structurePushforwardComparisonPlus f)))
  have : IsIso (I.map ((J ⋙ P).map φ)) := I.map_isIso (P.map (J.map φ))
  have comm : I.map φ ≫ (I.mapTriangle.obj q).mor₂ =
      (I.mapTriangle.obj p).mor₂ ≫ I.map ((J ⋙ P).map φ) := by
    change I.map φ ≫ I.map (η.app (structurePushforwardPlus f)) =
      I.map (η.app (derivedStructureModulePlus X)) ≫ I.map ((J ⋙ P).map φ)
    exact (I.map_comp _ _).symm.trans <|
      (congrArg I.map (η.naturality φ)).trans (I.map_comp _ _)
  have hIso : IsIso (I.map φ) := by
    apply isIso_of_restriction_and_vanishing (I.map_distinguished p hs) (I.map_distinguished q ht)
      _ _ comm ((d : ℤ) + 2)
    · exact fun i hi ↦ S.isZero_homology_of_isGE _ i hi
    · exact fun i hi ↦ T.isZero_homology_of_isGE _ i hi
    · intro i hi
      exact IsZero.of_iso (isZero_single_obj_homology (ComplexShape.up ℤ) 0
        (structureModule X) i (by omega)) ((DerivedCategory.homologyFunctorFactors X.Modules i).app _)
    · intro i hi
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
      let R := injectiveResolution (structureModule Y)
      exact ((hHigh j (by omega)).of_iso (structureDirectImageHomologyIso f R j)).of_iso
        ((DerivedCategory.homologyFunctor X.Modules (j : ℤ)).mapIso (structureDirectImagePlusIso f R))
  exact @isIso_of_fully_faithful _ _ _ _ I _ _ _ _ φ hIso

end QtSelection.Geometry.Cohomology
