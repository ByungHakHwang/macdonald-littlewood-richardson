import QtSelection.Geometry.Cohomology.OpenDerivedBaseChange
import Mathlib.Topology.Sheaves.Abelian

/-!
# Restricting the cohomology sheaves of derived direct image

Exact open restriction commutes with taking cohomology, so the vanishing
of a higher direct image can be checked on a cover of the base.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex

namespace QtSelection.Geometry.Cohomology

universe u z

section Exact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

private def plusHomologyFactors (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory A]
    (i : ℤ) :
    DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.homologyFunctor A i ≅
      CochainComplex.Plus.ι A ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) i :=
  (associator _ _ _).symm ≪≫ isoWhiskerRight (DerivedCategory.Plus.QCompιIso A) _ ≪≫
    associator _ _ _ ≪≫ isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors A i)

/-- Taking homology after an exact derived functor is naturally isomorphic
to applying the ordinary functor to homology. -/
def exactRightDerivedHomologyNatIso (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (i : ℤ) :
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D i ≅
      DerivedCategory.Plus.homologyFunctor C i ⋙ F := by
  let Q := (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ _)
  let H := DerivedCategory.Plus.homologyFunctor C i
  let H' := DerivedCategory.Plus.homologyFunctor D i
  let RF := F.rightDerivedFunctorPlus
  let Fc := F.mapCochainComplexPlus
  have hβ : IsIso F.rightDerivedFunctorPlusUnit :=
    (NatTrans.isIso_iff_isIso_app _).2
      (isIso_rightDerivedFunctorPlusUnit_app_of_exact F)
  let β := asIso F.rightDerivedFunctorPlusUnit
  let P := CochainComplex.Plus.ι C ⋙ shortComplexFunctor C (ComplexShape.up ℤ) i
  let eChain : Fc ⋙
      (CochainComplex.Plus.ι D ⋙ HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) i) ≅
      (CochainComplex.Plus.ι C ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i) ⋙ F :=
    isoWhiskerLeft P (ShortComplex.homologyFunctorIso F)
  let e : Q ⋙ (RF ⋙ H') ≅ Q ⋙ (H ⋙ F) :=
    (associator _ _ _).symm ≪≫ isoWhiskerRight β.symm H' ≪≫
      associator _ _ _ ≪≫ isoWhiskerLeft Fc (plusHomologyFactors D i) ≪≫
      eChain ≪≫ isoWhiskerRight (plusHomologyFactors C i).symm F ≪≫ associator _ _ _
  exact Localization.liftNatIso Q (CochainComplex.Plus.quasiIso C) _ _ (RF ⋙ H') (H ⋙ F) e

/-- The isomorphism test for a fixed cohomology map after exact derivation
is the ordinary image of the cohomology map. -/
theorem isIso_homologyMap_rightDerivedFunctorPlus_of_exact (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K L : DerivedCategory.Plus C} (a : K ⟶ L) (i : ℤ)
    (h : IsIso (F.map ((DerivedCategory.Plus.homologyFunctor C i).map a))) :
    IsIso ((DerivedCategory.Plus.homologyFunctor D i).map (F.rightDerivedFunctorPlus.map a)) := by
  let e := exactRightDerivedHomologyNatIso F i
  have hw := e.hom.naturality a
  change (DerivedCategory.Plus.homologyFunctor D i).map (F.rightDerivedFunctorPlus.map a) ≫
    e.hom.app L = e.hom.app K ≫ F.map ((DerivedCategory.Plus.homologyFunctor C i).map a) at hw
  apply (isIso_comp_right_iff _ (e.hom.app L)).1
  rw [hw]
  infer_instance


/-- Cohomology of the right derived image of an exact functor is its
ordinary image on cohomology. -/
def exactRightDerivedHomologyIso (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : DerivedCategory.Plus C) (i : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D i).obj (F.rightDerivedFunctorPlus.obj K) ≅
      F.obj ((DerivedCategory.Plus.homologyFunctor C i).obj K) :=
  (exactRightDerivedHomologyNatIso F i).app K

end Exact


variable {X Y : Scheme.{u}} [HasDerivedCategory.{z} X.Modules] [HasDerivedCategory.{z} Y.Modules]

/-- Higher direct images of the structure sheaf commute with open base change. -/
def structureHigherDirectImageRestrictIso (f : Y ⟶ X) (U : X.Opens)
    [HasDerivedCategory.{z} U.toScheme.Modules]
    [HasDerivedCategory.{z} (f ⁻¹ᵁ U).toScheme.Modules] (n : ℕ) :
    (Scheme.Modules.restrictFunctor U.ι).obj (((Scheme.Modules.pushforward f).rightDerived n).obj
      (structureModule Y)) ≅
    ((Scheme.Modules.pushforward (f ∣_ U)).rightDerived n).obj (structureModule (f ⁻¹ᵁ U).toScheme) := by
  let F := Scheme.Modules.restrictFunctor U.ι
  let H := DerivedCategory.Plus.homologyFunctor U.toScheme.Modules (n : ℤ)
  let H₀ := DerivedCategory.Plus.homologyFunctor X.Modules (n : ℤ)
  let I := injectiveResolution (structureModule Y)
  let J := injectiveResolution (structureModule (f ⁻¹ᵁ U).toScheme)
  let e : H₀.obj (structurePushforwardPlus f) ≅
      ((Scheme.Modules.pushforward f).rightDerived n).obj (structureModule Y) :=
    (DerivedCategory.homologyFunctor X.Modules (n : ℤ)).mapIso (structureDirectImagePlusIso f I) ≪≫
      structureDirectImageHomologyIso f I n
  let e' : H.obj (structurePushforwardPlus (f ∣_ U)) ≅
      ((Scheme.Modules.pushforward (f ∣_ U)).rightDerived n).obj
        (structureModule (f ⁻¹ᵁ U).toScheme) :=
    (DerivedCategory.homologyFunctor U.toScheme.Modules (n : ℤ)).mapIso
      (structureDirectImagePlusIso (f ∣_ U) J) ≪≫ structureDirectImageHomologyIso (f ∣_ U) J n
  exact F.mapIso e.symm ≪≫ (exactRightDerivedHomologyIso
      (Scheme.Modules.restrictFunctor U.ι) (structurePushforwardPlus f) (n : ℤ)).symm ≪≫
    H.mapIso (structurePushforwardRestrictIso f U) ≪≫ e'

omit [HasDerivedCategory.{z} X.Modules] in
/-- A sheaf of modules vanishes if its restrictions to open neighborhoods
of every point vanish. -/
theorem isZero_modules_of_local_restrictions (M : X.Modules)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsZero ((Scheme.Modules.restrictFunctor U.ι).obj M)) :
    IsZero M := by
  let F := SheafOfModules.toSheaf.{u} X.ringCatSheaf
  have hz : IsZero (F.obj M) := by
    apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero (F.obj M)).mpr
    intro x
    obtain ⟨U, hx, hU⟩ := h x
    let x' : U.toScheme := ⟨x, hx⟩
    let iso := (Scheme.Modules.restrictStalkNatIso U.ι x').app M
    have hzero := (Scheme.Modules.toPresheaf U.toScheme ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x').map_isZero hU
    exact hzero.of_iso iso.symm
  rw [IsZero.iff_id_eq_zero]
  apply F.map_injective
  exact (F.map_id M).trans (hz.eq_of_src _ _)

omit [HasDerivedCategory.{z} X.Modules] [HasDerivedCategory.{z} Y.Modules] in
/-- Vanishing of higher structure direct image can be checked on open
neighborhoods of all points. -/
theorem isZero_structureHigherDirectImage_of_local (f : Y ⟶ X) (n : ℕ)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      IsZero (((Scheme.Modules.pushforward (f ∣_ U)).rightDerived n).obj
        (structureModule (f ⁻¹ᵁ U).toScheme))) :
    IsZero (((Scheme.Modules.pushforward f).rightDerived n).obj (structureModule Y)) := by
  apply isZero_modules_of_local_restrictions
  intro x
  obtain ⟨U, hx, hU⟩ := h x
  let _ : HasDerivedCategory.{u + 1} X.Modules := HasDerivedCategory.standard _
  let _ : HasDerivedCategory.{u + 1} Y.Modules := HasDerivedCategory.standard _
  let _ : HasDerivedCategory.{u + 1} U.toScheme.Modules := HasDerivedCategory.standard _
  let _ : HasDerivedCategory.{u + 1} (f ⁻¹ᵁ U).toScheme.Modules := HasDerivedCategory.standard _
  exact ⟨U, hx, hU.of_iso (structureHigherDirectImageRestrictIso f U n)⟩

end QtSelection.Geometry.Cohomology
