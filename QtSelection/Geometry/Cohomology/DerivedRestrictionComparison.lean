import QtSelection.Geometry.Cohomology.OpenHigherDirectImage
import QtSelection.Geometry.Cohomology.DerivedComparisonOrdinaryUnit

/-!
# Maps on homology commute with exact derived restriction
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex
open AlgebraicGeometry Opposite

namespace QtSelection.Geometry.Cohomology

section Structure

universe u

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (U : X.Opens)

set_option quotPrecheck false

local notation "V" => f ⁻¹ᵁ U
local notation "L" => Scheme.Modules.restrictFunctor U.ι
local notation "G" => Scheme.Modules.pushforward (f ∣_ U)

private theorem ordinaryStructureComparison_app_apply {A B : Scheme.{u}}
    (g : B ⟶ A) (W : A.Opens) (x : Γ(A, W)) :
    (show structureModule A ⟶ (Scheme.Modules.pushforward g).obj (structureModule B) from
      SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom).app W x = g.app W x := rfl

private theorem restrictUnitIso_ι_hom_app_apply (W : U.toScheme.Opens)
    (x : Γ(X, U.ι ''ᵁ W)) : (Scheme.Modules.restrictUnitIso U.ι).hom.app W x = x := by
  change (U.ι.appIso W).hom x = x
  rw [Scheme.Opens.ι_appIso]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the ordinary structure comparison is the comparison
for the morphism restricted to the open. -/
theorem restrict_ordinaryStructureComparison :
    (L).map (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
      (pushforwardRestrictIso f U).hom.app (structureModule Y) ≫
      (G).map (Scheme.Modules.restrictUnitIso (V).ι).hom =
    (Scheme.Modules.restrictUnitIso U.ι).hom ≫
      SheafOfModules.unitToPushforwardObjUnit (f ∣_ U).toRingCatSheafHom := by
  apply Scheme.Modules.hom_ext
  intro W
  simp only [Scheme.Modules.Hom.comp_app, pushforwardRestrictIso_hom_app_app,
    Scheme.Modules.pushforward_map_app, restrictFunctor_map_app]
  apply ConcreteCategory.hom_ext
  intro x
  simp only [ConcreteCategory.comp_apply, ordinaryStructureComparison_app_apply]
  change Γ(X, U.ι ''ᵁ W) at x
  let w := (f ∣_ U) ⁻¹ᵁ W
  let y : Γ(Y, (V).ι ''ᵁ w) := Y.presheaf.map
    (eqToHom (image_morphismRestrict_preimage f U W)).op (f.app (U.ι ''ᵁ W) x)
  have hL := restrictUnitIso_ι_hom_app_apply (f ⁻¹ᵁ U) w y
  have hR := restrictUnitIso_ι_hom_app_apply U W x
  have hMap : y = (f ∣_ U).app W x := by
    dsimp only [y]
    rw [morphismRestrict_app, CommRingCat.comp_apply]
    rfl
  exact hL.trans (hMap.trans ((congrArg (fun s ↦ (f ∣_ U).app W s) hR).symm))


/-- If the ordinary structure comparison over an open is invertible,
so is the restriction of the ambient comparison. -/
theorem isIso_restrict_ordinaryStructureComparison
    (h : IsIso (SheafOfModules.unitToPushforwardObjUnit (f ∣_ U).toRingCatSheafHom)) :
    IsIso ((L).map (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)) := by
  let e := (pushforwardRestrictIso f U).hom.app (structureModule Y) ≫
    (G).map (Scheme.Modules.restrictUnitIso (V).ι).hom
  have he : IsIso e := IsIso.comp_isIso'
    ((pushforwardRestrictIso f U).app (structureModule Y)).isIso_hom
    ((G).mapIso (Scheme.Modules.restrictUnitIso (V).ι)).isIso_hom
  apply (isIso_comp_right_iff _ e).1
  change IsIso ((L).map _ ≫ _ ≫ _)
  rw [restrict_ordinaryStructureComparison f U]
  exact IsIso.comp_isIso' (Scheme.Modules.restrictUnitIso U.ι).isIso_hom h


universe z

variable [HasDerivedCategory.{z} X.Modules] [HasDerivedCategory.{z} Y.Modules]
  [HasDerivedCategory.{z} U.toScheme.Modules]
  [HasDerivedCategory.{z} (f ⁻¹ᵁ U).toScheme.Modules]

set_option backward.isDefEq.respectTransparency false in
/-- The restricted canonical map is invertible if its degree-zero comparison
is invertible and the positive direct images vanish on the open. -/
theorem isIso_restrict_structurePushforwardComparisonPlus_of_higherVanishing
    (h₀ : IsIso ((L).map ((DerivedCategory.Plus.homologyFunctor X.Modules 0).map
      (structurePushforwardComparisonPlus f))))
    (hHigh : ∀ i : ℕ, 0 < i → IsZero (((G).rightDerived i).obj
      (structureModule (V).toScheme))) :
    IsIso ((L).rightDerivedFunctorPlus.map (structurePushforwardComparisonPlus f)) := by
  let Z := U.toScheme
  let a := (L).rightDerivedFunctorPlus.map (structurePushforwardComparisonPlus f)
  refine @isIso_of_fully_faithful _ _ _ _
    (DerivedCategory.Plus.ι : DerivedCategory.Plus Z.Modules ⥤ _) _ _ _ _ a ?_
  apply (DerivedCategory.isIso_iff Z.Modules _).2
  intro i
  change IsIso ((DerivedCategory.Plus.homologyFunctor Z.Modules i).map a)
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · let H := DerivedCategory.Plus.homologyFunctor Z.Modules i
    have hS : IsZero (H.obj ((L).rightDerivedFunctorPlus.obj (derivedStructureModulePlus X))) :=
      ((isZero_single_obj_homology (ComplexShape.up ℤ) 0 (structureModule Z) i (ne_of_lt hi)).of_iso
        ((DerivedCategory.homologyFunctorFactors Z.Modules i).app _)).of_iso
          (H.mapIso (derivedRestrictionStructureIso U.ι))
    let I := injectiveResolution (structureModule (V).toScheme)
    have hT : IsZero (H.obj ((L).rightDerivedFunctorPlus.obj (structurePushforwardPlus f))) := by
      apply IsZero.of_iso (isZero_structureDirectImageHomology_of_neg (f ∣_ U) I i hi)
      exact H.mapIso (structurePushforwardRestrictIso f U) ≪≫ (DerivedCategory.homologyFunctor Z.Modules i).mapIso
        (structureDirectImagePlusIso (f ∣_ U) I)
    exact hS.isIso hT _
  · exact isIso_homologyMap_rightDerivedFunctorPlus_of_exact L (structurePushforwardComparisonPlus f) 0 h₀
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hi)
    let H := DerivedCategory.Plus.homologyFunctor Z.Modules (j : ℤ)
    have hS : IsZero (H.obj ((L).rightDerivedFunctorPlus.obj (derivedStructureModulePlus X))) :=
      ((isZero_single_obj_homology (ComplexShape.up ℤ) 0 (structureModule Z) (j : ℤ) (ne_of_gt hi)).of_iso
        ((DerivedCategory.homologyFunctorFactors Z.Modules (j : ℤ)).app _)).of_iso
          (H.mapIso (derivedRestrictionStructureIso U.ι))
    let I := injectiveResolution (structureModule (V).toScheme)
    have hT : IsZero (H.obj ((L).rightDerivedFunctorPlus.obj (structurePushforwardPlus f))) :=
      (hHigh j (by omega)).of_iso (H.mapIso (structurePushforwardRestrictIso f U) ≪≫
        (DerivedCategory.homologyFunctor Z.Modules (j : ℤ)).mapIso
          (structureDirectImagePlusIso (f ∣_ U) I) ≪≫ structureDirectImageHomologyIso (f ∣_ U) I j)
    exact hS.isIso hT _


set_option backward.isDefEq.respectTransparency false in
/-- If the ordinary structure comparison is an isomorphism over an open
and its positive direct images vanish, the ambient canonical derived
comparison restricts to an isomorphism on that open. -/
theorem isIso_restrict_structurePushforwardComparisonPlus_of_openVanishing
    (h₀ : IsIso (SheafOfModules.unitToPushforwardObjUnit (f ∣_ U).toRingCatSheafHom))
    (hHigh : ∀ i : ℕ, 0 < i → IsZero (((G).rightDerived i).obj (structureModule (V).toScheme))) :
    IsIso ((L).rightDerivedFunctorPlus.map (structurePushforwardComparisonPlus f)) := by
  apply isIso_restrict_structurePushforwardComparisonPlus_of_higherVanishing f U _ hHigh
  let H := DerivedCategory.Plus.homologyFunctor X.Modules 0
  let a := H.map (structurePushforwardComparisonPlus f)
  let eS := structureComparisonPlusSourceHomologyZeroIso (X := X)
  let eT := structureComparisonPlusTargetHomologyZeroIso f
  have heS : IsIso ((L).map eS.inv) := ((L).mapIso eS.symm).isIso_hom
  have heT : IsIso ((L).map eT.hom) := ((L).mapIso eT).isIso_hom
  change IsIso ((L).map a)
  apply (isIso_comp_right_iff _ ((L).map eT.hom)).1
  apply (isIso_comp_left_iff ((L).map eS.inv) _).1
  rw [← (L).map_comp, ← (L).map_comp]
  change IsIso ((L).map (eS.inv ≫ a ≫ eT.hom))
  rw [show eS.inv ≫ a ≫ eT.hom = _ from structurePushforwardComparisonPlus_homologyMap_zero f]
  exact isIso_restrict_ordinaryStructureComparison f U h₀

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism of canonical derived comparisons on the open gives
an isomorphism for the restriction of the ambient comparison. -/
theorem isIso_restrict_structurePushforwardComparisonPlus_of_open
    [IsIso (structurePushforwardComparisonPlus (f ∣_ U))] :
    IsIso ((L).rightDerivedFunctorPlus.map (structurePushforwardComparisonPlus f)) := by
  apply isIso_restrict_structurePushforwardComparisonPlus_of_openVanishing f U
    (isIso_structureUnit_of_isIso_structurePushforwardComparisonPlus (f ∣_ U))
  intro j hj
  let Z := U.toScheme
  let H := DerivedCategory.Plus.homologyFunctor Z.Modules (j : ℤ)
  let I := injectiveResolution (structureModule (V).toScheme)
  have hS : IsZero (H.obj (derivedStructureModulePlus Z)) :=
    (isZero_single_obj_homology (ComplexShape.up ℤ) 0 (structureModule Z) (j : ℤ) (by omega)).of_iso
      ((DerivedCategory.homologyFunctorFactors Z.Modules (j : ℤ)).app _)
  have hT : IsZero (H.obj (structurePushforwardPlus (f ∣_ U))) :=
    hS.of_iso (H.mapIso (asIso (structurePushforwardComparisonPlus (f ∣_ U)))).symm
  exact hT.of_iso (((DerivedCategory.homologyFunctor Z.Modules (j : ℤ)).mapIso
    (structureDirectImagePlusIso (f ∣_ U) I) ≪≫ structureDirectImageHomologyIso (f ∣_ U) I j).symm)

end Structure

end QtSelection.Geometry.Cohomology
