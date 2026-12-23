import QtSelection.Geometry.Cohomology.SchemeOpenSupport

/-!
# Recognizing the canonical derived structure comparison

An ordinary isomorphism of structure modules and vanishing of the
positive direct images identify the derived comparison itself.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace QtSelection.Geometry.Cohomology

universe u z

variable {X Y : Scheme.{u}}

/-- The structure comparison before extending the resolution to integer degrees. -/
def structureDirectImageComparisonNat (f : Y ⟶ X) (I : InjectiveResolution (structureModule Y)) :
    (CochainComplex.single₀ X.Modules).obj (structureModule X) ⟶
      ((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex :=
  (CochainComplex.single₀ X.Modules).map (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
    (singleMapHomologicalComplex (Scheme.Modules.pushforward f) (ComplexShape.up ℕ) 0).inv.app
      (structureModule Y) ≫
    ((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι

set_option backward.isDefEq.respectTransparency false in
/-- In degree zero, under the canonical single-complex and resolution
identifications, the structure comparison is the ordinary structure unit. -/
theorem structureDirectImageComparisonNat_cyclesMap_zero (f : Y ⟶ X)
    (I : InjectiveResolution (structureModule Y)) :
    (singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 (structureModule X)).inv ≫
        cyclesMap (structureDirectImageComparisonNat f I) 0 =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
        I.toRightDerivedZero' (Scheme.Modules.pushforward f) := by
  let M := structureModule X
  let N := structureModule Y
  let F := Scheme.Modules.pushforward f
  let ε : M ⟶ F.obj N := SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  let B := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let α := structureDirectImageComparisonNat f I
  change (singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 M).inv ≫ cyclesMap α 0 =
    ε ≫ I.toRightDerivedZero' F
  apply (cancel_mono (B.iCycles 0)).mp
  rw [Category.assoc, cyclesMap_i, Category.assoc, I.toRightDerivedZero'_comp_iCycles]
  rw [← Category.assoc, singleObjCyclesSelfIso_inv_iCycles]
  simp only [α, structureDirectImageComparisonNat, comp_f, single_map_f_self,
    singleMapHomologicalComplex_inv_app_self, Functor.mapHomologicalComplex_map_f, Category.assoc]
  simp only [singleObjXSelf, singleObjXIsoOfEq, eqToIso_refl, Iso.refl_hom, Iso.refl_inv]
  change 𝟙 M ≫ 𝟙 M ≫ ε ≫ 𝟙 (F.obj N) ≫ 𝟙 (F.obj N) ≫ F.map (𝟙 N) ≫ F.map (I.ι.f 0) =
    ε ≫ F.map (I.ι.f 0)
  rw [Category.id_comp, Category.id_comp, F.map_id]
  exact congrArg (fun a ↦ ε ≫ a)
    ((Category.id_comp (𝟙 (F.obj N) ≫ F.map (I.ι.f 0))).trans (Category.id_comp _))

set_option backward.isDefEq.respectTransparency false in
/-- On the natural-degree model the zeroth homology map is the ordinary
structure comparison composed with the resolution's augmentation. -/
theorem structureDirectImageComparisonNat_homologyMap_zero (f : Y ⟶ X)
    (I : InjectiveResolution (structureModule Y)) :
    (singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (structureModule X)).inv ≫
      homologyMap (structureDirectImageComparisonNat f I) 0 =
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
      I.toRightDerivedZero' (Scheme.Modules.pushforward f) ≫
      (((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        I.cocomplex).homologyπ 0 := by
  rw [← singleObjCyclesSelfIso_inv_homologyπ, Category.assoc, homologyπ_naturality,
    ← Category.assoc, structureDirectImageComparisonNat_cyclesMap_zero, Category.assoc]

/-- The degree-zero source of the extended structure comparison identifies
with the ordinary structure module. -/
def structureComparisonSourceHomologyZeroIso (X : Scheme.{u}) :
    ((single X.Modules (ComplexShape.up ℤ) 0).obj (structureModule X)).homology 0 ≅
      structureModule X :=
  (homologyFunctor X.Modules (ComplexShape.up ℤ) 0).mapIso
    (extendSingleIso ComplexShape.embeddingUpNat (structureModule X) 0 0 rfl).symm ≪≫
  extendHomologyIso _ ComplexShape.embeddingUpNat (j := 0) rfl ≪≫
  singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (structureModule X)

/-- The degree-zero target identifies with the ordinary structure module
pushforward by left exactness. -/
def structureComparisonTargetHomologyZeroIso (f : Y ⟶ X)
    (I : InjectiveResolution (structureModule Y)) :
    (structureDirectImageComplex f I).homology 0 ≅
      (Scheme.Modules.pushforward f).obj (structureModule Y) := by
  let F := Scheme.Modules.pushforward f
  let B := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  exact extendHomologyIso B ComplexShape.embeddingUpNat (j := 0) rfl ≪≫
    (asIso (B.homologyπ 0)).symm ≪≫ (asIso (I.toRightDerivedZero' F)).symm

set_option backward.isDefEq.respectTransparency false in
/-- In degree zero, the extended comparison is the ordinary structure
pullback map under the source and target homology identifications. -/
theorem structureDirectImageComparisonComplex_homologyMap_zero (f : Y ⟶ X)
    (I : InjectiveResolution (structureModule Y)) :
    (structureComparisonSourceHomologyZeroIso X).inv ≫
      homologyMap (structureDirectImageComparisonComplex f I) 0 ≫
      (structureComparisonTargetHomologyZeroIso f I).hom =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
  let M := structureModule X
  let F := Scheme.Modules.pushforward f
  let A := (CochainComplex.single₀ X.Modules).obj M
  let B := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let α := structureDirectImageComparisonNat f I
  let β := extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl
  let H := homologyFunctor X.Modules (ComplexShape.up ℤ) 0
  let a := extendHomologyIso A ComplexShape.embeddingUpNat (j := 0) (show (0 : ℤ) = 0 from rfl)
  let b := extendHomologyIso B ComplexShape.embeddingUpNat (j := 0) (show (0 : ℤ) = 0 from rfl)
  let s := singleObjHomologySelfIso (ComplexShape.up ℕ) 0 M
  let e := asIso (B.homologyπ 0)
  let g := asIso (I.toRightDerivedZero' F)
  change (s.inv ≫ a.inv ≫ H.map β.hom) ≫
    H.map (β.inv ≫ extendMap α ComplexShape.embeddingUpNat) ≫ b.hom ≫ e.inv ≫ g.inv = _
  rw [H.map_comp]
  simp only [Category.assoc, ← H.map_comp_assoc, Iso.hom_inv_id_assoc]
  change s.inv ≫ a.inv ≫ homologyMap (extendMap α ComplexShape.embeddingUpNat) 0 ≫
    b.hom ≫ e.inv ≫ g.inv = _
  rw [extendHomologyIso_hom_naturality_assoc (φ := α) ComplexShape.embeddingUpNat
    (j := 0) (j' := 0) rfl]
  change s.inv ≫ a.inv ≫ a.hom ≫ homologyMap α 0 ≫ e.inv ≫ g.inv = _
  rw [Iso.inv_hom_id_assoc, ← Category.assoc s.inv,
    structureDirectImageComparisonNat_homologyMap_zero]
  let ε : M ⟶ F.obj (structureModule Y) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  change (ε ≫ g.hom ≫ e.hom) ≫ e.inv ≫ g.inv = ε
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero comparison on the injective-resolution model is an
isomorphism when the ordinary structure comparison is an isomorphism. -/
theorem quasiIsoAt_structureDirectImageComparisonComplex_zero (f : Y ⟶ X)
    (I : InjectiveResolution (structureModule Y))
    (h : IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)) :
    QuasiIsoAt (structureDirectImageComparisonComplex f I) 0 := by
  let M := structureModule X
  let α := structureDirectImageComparisonNat f I
  have hIsoHomology : IsIso (homologyMap α 0) := by
    rw [← isIso_comp_left_iff (singleObjHomologySelfIso (ComplexShape.up ℕ) 0 M).inv]
    change IsIso ((singleObjHomologySelfIso (ComplexShape.up ℕ) 0 (structureModule X)).inv ≫
      homologyMap (structureDirectImageComparisonNat f I) 0)
    rw [structureDirectImageComparisonNat_homologyMap_zero]
    infer_instance
  change QuasiIsoAt ((extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl).inv ≫
    extendMap α ComplexShape.embeddingUpNat) 0
  have : QuasiIsoAt (extendMap α ComplexShape.embeddingUpNat) 0 :=
    (quasiIsoAt_extendMap_iff (φ := α) ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).2
      ((quasiIsoAt_iff_isIso_homologyMap _ _).2 hIsoHomology)
  infer_instance

/-- The canonical derived comparison is an isomorphism given its
ordinary comparison and the positive higher structure direct images. -/
theorem isIso_structurePushforwardComparisonPlus_of_higherVanishing
    [HasDerivedCategory.{z} X.Modules] [HasDerivedCategory.{z} Y.Modules]
    (f : Y ⟶ X) (h₀ : IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom))
    (hHigher : ∀ i : ℕ, 0 < i → IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj
      (structureModule Y))) :
    IsIso (structurePushforwardComparisonPlus f) := by
  let I := injectiveResolution (structureModule Y)
  let α := structureDirectImageComparisonComplex f I
  have hα : QuasiIso α := by
    constructor
    intro i
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
      exact (isZero_single_obj_homology (ComplexShape.up ℤ) 0 (structureModule X) i
        (ne_of_lt hi)).isIso (ShortComplex.isZero_homology_of_isZero_X₂ _
          (isZero_extend_X _ ComplexShape.embeddingUpNat i (by intro j; change (j : ℤ) ≠ i; omega))) _
    · exact quasiIsoAt_structureDirectImageComparisonComplex_zero f I h₀
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hi)
      apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
      exact (isZero_single_obj_homology (ComplexShape.up ℤ) 0 (structureModule X) (j : ℤ)
        (ne_of_gt hi)).isIso ((hHigher j (by omega)).of_iso
          (extendHomologyIso _ ComplexShape.embeddingUpNat (j := j) rfl ≪≫
            (I.isoRightDerivedObj (Scheme.Modules.pushforward f) j).symm)) _
  have hQ : IsIso (structureDirectImageComparison f I) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso X.Modules α).2 hα
  have hP : IsIso (DerivedCategory.Plus.ι.map (structurePushforwardComparisonPlus f)) := by
    rw [structurePushforwardComparisonPlus, Functor.map_preimage]
    exact IsIso.comp_isIso' hQ (structureDirectImagePlusIso f I).isIso_inv
  exact isIso_of_fully_faithful DerivedCategory.Plus.ι _

end QtSelection.Geometry.Cohomology
