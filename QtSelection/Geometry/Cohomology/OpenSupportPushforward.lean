import QtSelection.Geometry.Cohomology.DerivedOpenExtension

/-!
# Comparing open support before and after pushforward
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CategoryTheory.Functor

namespace QtSelection.Geometry.Cohomology

universe u z

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (U : X.Opens)

set_option quotPrecheck false

local notation "V" => f ⁻¹ᵁ U
local notation "L" => Scheme.Modules.restrictFunctor U.ι
local notation "L'" => Scheme.Modules.restrictFunctor (V).ι
local notation "R" => Scheme.Modules.pushforward U.ι
local notation "R'" => Scheme.Modules.pushforward (V).ι
local notation "F" => Scheme.Modules.pushforward f
local notation "G" => Scheme.Modules.pushforward (f ∣_ U)

/-- Ordinary base change compares pushforward of the open restriction of
a module with open restriction of its pushforward. -/
def openPushforwardUnitIso : (F ⋙ L) ⋙ R ≅ (L' ⋙ R') ⋙ F :=
  isoWhiskerRight (pushforwardRestrictIso f U) R ≪≫
    associator L' G R ≪≫ isoWhiskerLeft L' (pushforwardAcrossOpen f U).symm ≪≫
    (associator L' R' F).symm

set_option backward.isDefEq.respectTransparency false in
theorem openPushforwardUnitIso_hom_unit (N : Y.Modules) :
    (Scheme.Modules.restrictAdjunction U.ι).unit.app ((F).obj N) ≫
      (openPushforwardUnitIso f U).hom.app N =
    (F).map ((Scheme.Modules.restrictAdjunction (V).ι).unit.app N) := by
  apply Scheme.Modules.hom_ext
  intro W
  simp only [openPushforwardUnitIso, Iso.trans_hom, NatTrans.comp_app, isoWhiskerRight_hom,
    isoWhiskerLeft_hom, whiskerRight_app, whiskerLeft_app, associator_hom_app, Iso.symm_hom,
    associator_inv_app, Category.comp_id, Category.id_comp, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.restrictAdjunction_unit_app_app, Scheme.Modules.pushforward_map_app,
    pushforwardRestrictIso_hom_app_app, pushforwardAcrossOpen_inv_app_app]
  simp only [Scheme.Modules.pushforward_obj_presheaf_map, Scheme.Modules.restrict_map]
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun h ↦ N.presheaf.map h) (Subsingleton.elim _ _)


section DerivedUnits

variable [HasDerivedCategory.{z} X.Modules] [HasDerivedCategory.{z} Y.Modules]

set_option backward.isDefEq.respectTransparency false in
/-- The derived restriction unit is given on complexes by the ordinary
unit followed by the two derived comparison maps. -/
theorem derivedOpenRestrictionUnit_app_Q (j : Y ⟶ X) [IsOpenImmersion j]
    (K : CochainComplex.Plus X.Modules) :
    (derivedOpenRestrictionUnit j).app (DerivedCategory.Plus.Q.obj K) =
      DerivedCategory.Plus.Q.map
        ((Scheme.Modules.restrictAdjunction j).unit.mapCochainComplexPlus.app K) ≫
      (Scheme.Modules.pushforward j).rightDerivedFunctorPlusUnit.app
        ((Scheme.Modules.restrictFunctor j).mapCochainComplexPlus.obj K) ≫
      (Scheme.Modules.pushforward j).rightDerivedFunctorPlus.map
        ((Scheme.Modules.restrictFunctor j).rightDerivedFunctorPlusUnit.app K) := by
  let L₀ := Scheme.Modules.restrictFunctor j
  let R₀ := Scheme.Modules.pushforward j
  let η := (Scheme.Modules.restrictAdjunction j).unit
  have hI := rightDerivedFunctorPlusIdentityIso_fac_app X.Modules K
  have hinv : (𝟭 X.Modules).rightDerivedFunctorPlusUnit.app K =
      (rightDerivedFunctorPlusIdentityIso X.Modules).inv.app (DerivedCategory.Plus.Q.obj K) := by
    apply (cancel_mono ((rightDerivedFunctorPlusIdentityIso X.Modules).hom.app
      (DerivedCategory.Plus.Q.obj K))).mp
    rw [hI, Iso.inv_hom_id_app]
    rfl
  change (rightDerivedFunctorPlusIdentityIso X.Modules).inv.app _ ≫
      η.rightDerivedFunctorPlus.app _ ≫
      (rightDerivedFunctorPlusCompIso L₀ R₀).hom.app _ = _
  rw [← hinv, η.rightDerivedFunctorPlus_fac_app_assoc]
  unfold rightDerivedFunctorPlusCompIso
  rw [rightDerivedFunctorPlusCompIsoOfUnit_fac_app]


private def complexComparisonIso {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] {F₀ F₁ : C ⥤ D} [F₀.Additive] [F₁.Additive]
    (e : F₀ ≅ F₁) (K : CochainComplex.Plus C) :
    F₀.mapCochainComplexPlus.obj K ≅ F₁.mapCochainComplexPlus.obj K where
  hom := e.hom.mapCochainComplexPlus.app K
  inv := e.inv.mapCochainComplexPlus.app K
  hom_inv_id := by
    have h := e.hom.mapCochainComplexPlus_comp e.inv
    rw [e.hom_inv_id, NatTrans.mapCochainComplexPlus_id] at h
    exact congrArg (fun t : F₀.mapCochainComplexPlus ⟶ F₀.mapCochainComplexPlus ↦ t.app K) h.symm
  inv_hom_id := by
    have h := e.inv.mapCochainComplexPlus_comp e.hom
    rw [e.inv_hom_id, NatTrans.mapCochainComplexPlus_id] at h
    exact congrArg (fun t : F₁.mapCochainComplexPlus ⟶ F₁.mapCochainComplexPlus ↦ t.app K) h.symm

variable [HasDerivedCategory.{z} U.toScheme.Modules]
  [HasDerivedCategory.{z} (f ⁻¹ᵁ U).toScheme.Modules]

local notation "Fᵈ" => (F).rightDerivedFunctorPlus
local notation "Lᵈ" => (L).rightDerivedFunctorPlus
local notation "Rᵈ" => (R).rightDerivedFunctorPlus
local notation "L'ᵈ" => (L').rightDerivedFunctorPlus
local notation "R'ᵈ" => (R').rightDerivedFunctorPlus
local notation "η" => derivedOpenRestrictionUnit U.ι
local notation "η'" => derivedOpenRestrictionUnit (V).ι

set_option backward.isDefEq.respectTransparency false in
/-- On an injective complex, the ordinary comparison gives the derived
comparison once open pushforward computes the restricted image complex. -/
theorem exists_openSupportUnitIso_of_injectiveComplex
    (K : CochainComplex.Plus Y.Modules) (hK : ∀ i, Injective (K.obj.X i))
    (hR : IsIso ((R).rightDerivedFunctorPlusUnit.app
      ((L).mapCochainComplexPlus.obj ((F).mapCochainComplexPlus.obj K)))) :
    ∃ e : ((Lᵈ) ⋙ (Rᵈ)).obj ((Fᵈ).obj (DerivedCategory.Plus.Q.obj K)) ≅
      (Fᵈ).obj (((L'ᵈ) ⋙ (R'ᵈ)).obj (DerivedCategory.Plus.Q.obj K)),
      (η).app ((Fᵈ).obj (DerivedCategory.Plus.Q.obj K)) ≫ e.hom =
        (Fᵈ).map ((η').app (DerivedCategory.Plus.Q.obj K)) := by
  let QX : CochainComplex.Plus X.Modules ⥤ DerivedCategory.Plus X.Modules := DerivedCategory.Plus.Q
  let QY : CochainComplex.Plus Y.Modules ⥤ DerivedCategory.Plus Y.Modules := DerivedCategory.Plus.Q
  let FK := (F).mapCochainComplexPlus.obj K
  let LFK := (L).mapCochainComplexPlus.obj FK
  let LK := (L').mapCochainComplexPlus.obj K
  let RK := (R').mapCochainComplexPlus.obj LK
  let a : QX.obj FK ≅ (Fᵈ).obj (QY.obj K) := by
    have := isIso_rightDerivedFunctorPlusUnit_app_of_injective F K hK
    exact asIso ((F).rightDerivedFunctorPlusUnit.app K)
  let b : QX.obj ((R).mapCochainComplexPlus.obj LFK) ≅
      ((Lᵈ) ⋙ (Rᵈ)).obj ((Fᵈ).obj (QY.obj K)) := by
    have := isIso_rightDerivedFunctorPlusUnit_app_of_exact L FK
    exact asIso ((R).rightDerivedFunctorPlusUnit.app LFK) ≪≫
      (Rᵈ).mapIso (asIso ((L).rightDerivedFunctorPlusUnit.app FK)) ≪≫
      ((Lᵈ) ⋙ (Rᵈ)).mapIso a
  let c : QX.obj ((F).mapCochainComplexPlus.obj RK) ≅
      (Fᵈ).obj (((L'ᵈ) ⋙ (R'ᵈ)).obj (QY.obj K)) := by
    have hLK (i : ℤ) : Injective (LK.obj.X i) := by
      let := hK i
      exact (L').injective_obj_of_injective (hK i)
    let : (R').PreservesInjectiveObjects := openPushforward_preservesInjectiveObjects (V).ι
    have hRK (i : ℤ) : Injective (RK.obj.X i) :=
      (R').injective_obj_of_injective (hLK i)
    have := isIso_rightDerivedFunctorPlusUnit_app_of_injective F RK hRK
    have := isIso_rightDerivedFunctorPlusUnit_app_of_injective R' LK hLK
    have := isIso_rightDerivedFunctorPlusUnit_app_of_injective L' K hK
    exact asIso ((F).rightDerivedFunctorPlusUnit.app RK) ≪≫ (Fᵈ).mapIso
      (asIso ((R').rightDerivedFunctorPlusUnit.app LK) ≪≫
        (R'ᵈ).mapIso (asIso ((L').rightDerivedFunctorPlusUnit.app K)))
  let e₀ := QX.mapIso (complexComparisonIso (openPushforwardUnitIso f U) K)
  have hA : a.hom ≫ (η).app ((Fᵈ).obj (QY.obj K)) =
      QX.map ((Scheme.Modules.restrictAdjunction U.ι).unit.mapCochainComplexPlus.app FK) ≫
        b.hom := by
    have h := (η).naturality a.hom
    change a.hom ≫ (η).app ((Fᵈ).obj (QY.obj K)) =
      (η).app (QX.obj FK) ≫ ((Lᵈ) ⋙ (Rᵈ)).map a.hom at h
    rw [h, derivedOpenRestrictionUnit_app_Q]
    simp only [b, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Category.assoc]
    rfl
  have hB : a.hom ≫ (Fᵈ).map ((η').app (QY.obj K)) =
      QX.map ((F).mapCochainComplexPlus.map
        ((Scheme.Modules.restrictAdjunction (V).ι).unit.mapCochainComplexPlus.app K)) ≫ c.hom := by
    rw [derivedOpenRestrictionUnit_app_Q]
    simp only [a, c, Iso.trans_hom, asIso_hom, Functor.mapIso_hom,
      Functor.map_comp]
    let t := (Scheme.Modules.restrictAdjunction (V).ι).unit.mapCochainComplexPlus.app K
    have h := (F).rightDerivedFunctorPlusUnit.naturality t
    change QX.map ((F).mapCochainComplexPlus.map t) ≫ (F).rightDerivedFunctorPlusUnit.app RK =
      (F).rightDerivedFunctorPlusUnit.app K ≫ (Fᵈ).map (QY.map t) at h
    rw [reassoc_of% h]
  refine ⟨b.symm ≪≫ e₀ ≪≫ c, ?_⟩
  apply (cancel_epi a.hom).mp
  change a.hom ≫ (η).app ((Fᵈ).obj (QY.obj K)) ≫ (b.symm ≪≫ e₀ ≪≫ c).hom =
    a.hom ≫ (Fᵈ).map ((η').app (QY.obj K))
  rw [hB]
  change a.hom ≫ (η).app ((Fᵈ).obj (QY.obj K)) ≫ (b.inv ≫ (e₀.hom ≫ c.hom)) = _
  rw [reassoc_of% hA, Iso.hom_inv_id_assoc]
  simp only [e₀, Functor.mapIso_hom, ← QX.map_comp_assoc]
  congr 2
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.Hom.ext
  funext i
  exact openPushforwardUnitIso_hom_unit f U (K.obj.X i)

end DerivedUnits

end QtSelection.Geometry.Cohomology
