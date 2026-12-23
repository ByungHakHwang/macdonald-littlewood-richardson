import QtSelection.Geometry.Cohomology.FlasqueComplex
import QtSelection.Geometry.Cohomology.DerivedComposition
import QtSelection.Geometry.Cohomology.HigherDirectImageLocalVanishing
import QtSelection.Geometry.Cohomology.OpenRestrictionInjective
import QtSelection.Upstream.Stacks.Cohomology.CechBasisVanishing

/-!
# Direct image of bounded-below flasque complexes

Bounded-below complexes of flasque modules compute derived direct images
of sheaves of modules. The computation uses the sectionwise exactness of
acyclic flasque cones.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry ComplexShape HomologicalComplex Opposite TopologicalSpace
open scoped ZeroObject

namespace QtSelection.Geometry.Cohomology

universe u z v w

variable {X Y : Scheme.{u}}

/-- A sheaf of modules is flasque when its sheaf of abelian groups is. -/
abbrev IsFlasqueModule (M : X.Modules) : Prop :=
  TopCat.Sheaf.IsFlasque (X := TopCat.of X) ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)

theorem isFlasqueModule_of_injective (M : X.Modules) [hM : Injective M] : IsFlasqueModule M where
  epi {_ _} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro y
    change ∃ x, (M.presheaf.map i) x = y
    obtain ⟨x, hx⟩ := @Stacks.Cohomology.InjectiveRestriction.injective_restriction_surjective
      _ _ X.ringCatSheaf M hM _ _ (leOfHom i.unop) y
    exact ⟨x, hx⟩

theorem isFlasqueModule_pushforward (f : Y ⟶ X) (M : Y.Modules) (hM : IsFlasqueModule M) :
    IsFlasqueModule ((Scheme.Modules.pushforward f).obj M) where
  epi {_ _} i := by
    change Epi (M.presheaf.map ((Opens.map f.base).map i.unop).op)
    exact hM.epi _

theorem isFlasqueModule_restrict (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules)
    (hM : IsFlasqueModule M) : IsFlasqueModule ((Scheme.Modules.restrictFunctor j).obj M) where
  epi {_ _} i := by
    change Epi (M.presheaf.map (j.opensFunctor.map i.unop).op)
    exact hM.epi _

set_option backward.isDefEq.respectTransparency false in
/-- Every direct image preserves acyclicity of bounded-below flasque
complexes. -/
theorem acyclic_pushforward_of_flasque (f : Y ⟶ X) (K : CochainComplex Y.Modules ℤ)
    (hK : K.Acyclic) (m : ℤ) [K.IsStrictlyGE m]
    (hF : ∀ i, IsFlasqueModule (K.X i)) :
    (((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  let K₀ : CochainComplex (SheafOfModules.{u} Y.ringCatSheaf) ℤ := K
  let TY := SheafOfModules.toSheaf.{u} Y.ringCatSheaf
  let TX := SheafOfModules.toSheaf.{u} X.ringCatSheaf
  let N : CochainComplex _ ℤ := (TY.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀
  let C := ((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  have hN : N.Acyclic := fun i ↦ ((K₀.sc i).exact_map_iff_of_faithful TY).mpr (hK i)
  have : N.IsStrictlyGE m := by
    constructor
    intro i hi
    exact TY.map_isZero (isZero_X_of_isStrictlySupported K _ i hi)
  intro i
  let S : ShortComplex (SheafOfModules.{u} X.ringCatSheaf) := C.sc i
  change S.Exact
  apply (S.exact_map_iff_of_faithful TX).mp
  apply sheaf_exact_of_sections_cofinal
  intro U x hx
  exact ⟨U, le_rfl, hx, FlasqueComplex.acyclic_sections N hN m hF (f ⁻¹ᵁ U) i⟩

section Cone

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{z} C]

private theorem isZero_Q_of_acyclic (K : CochainComplex C ℤ) (hK : K.Acyclic) :
    IsZero (DerivedCategory.Q.obj K) := by
  let f : DerivedCategory.Q.obj K ⟶ (0 : DerivedCategory C) := 0
  have h : IsIso f := by
    apply (DerivedCategory.isIso_iff C f).mpr
    intro i
    let H := DerivedCategory.homologyFunctor C i
    have hSrc : IsZero (H.obj (DerivedCategory.Q.obj K)) :=
      ((hK i).isZero_homology).of_iso ((DerivedCategory.homologyFunctorFactors C i).app K)
    exact hSrc.isIso (H.map_isZero (isZero_zero _)) _
  exact (isZero_zero _).of_iso (asIso f)

/-- A mapping cone is acyclic exactly when its defining map is a quasi-isomorphism. -/
theorem mappingCone_acyclic_iff {K L : CochainComplex C ℤ} (a : K ⟶ L) :
    (CochainComplex.mappingCone a).Acyclic ↔ QuasiIso a := by
  let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle a)
  have hT := DerivedCategory.mappingCone_triangle_distinguished a
  constructor
  · intro h
    apply (DerivedCategory.isIso_Q_map_iff_quasiIso C a).mp
    exact (T.isZero₃_iff_isIso₁ hT).mp (isZero_Q_of_acyclic _ h)
  · intro h
    have hIso := (DerivedCategory.isIso_Q_map_iff_quasiIso C a).mpr h
    have hZ : IsZero T.obj₃ := T.isZero₃_of_isIso₁ hT hIso
    intro i
    apply (exactAt_iff_isZero_homology _ _).mpr
    exact ((DerivedCategory.homologyFunctor C i).map_isZero hZ).of_iso
      ((DerivedCategory.homologyFunctorFactors C i).app (CochainComplex.mappingCone a)).symm

end Cone

/-- A mapping cone between termwise flasque complexes is termwise flasque. -/
theorem isFlasqueModule_mappingCone {K L : CochainComplex Y.Modules ℤ}
    (a : K ⟶ L) (hK : ∀ i, IsFlasqueModule (K.X i)) (hL : ∀ i, IsFlasqueModule (L.X i))
    (i : ℤ) : IsFlasqueModule ((CochainComplex.mappingCone a).X i) := by
  let K₀ : CochainComplex (SheafOfModules.{u} Y.ringCatSheaf) ℤ := K
  let L₀ : CochainComplex (SheafOfModules.{u} Y.ringCatSheaf) ℤ := L
  let a₀ : K₀ ⟶ L₀ := a
  let T := SheafOfModules.toSheaf.{u} Y.ringCatSheaf
  let : PreservesBinaryBiproducts T := preservesBinaryBiproducts_of_preservesBiproducts T
  let : PreservesBinaryBiproduct (K₀.X (i + 1)) (L₀.X i) T :=
    PreservesBinaryBiproducts.preserves
  let e := T.mapIso (HomologicalComplex.homotopyCofiber.XIsoBiprod a₀ i (i + 1) rfl) ≪≫
    T.mapBiprod (K₀.X (i + 1)) (L₀.X i)
  exact FlasqueComplex.isFlasque_of_iso e.symm (FlasqueComplex.isFlasque_biprod _ _ (hK _) (hL _))

set_option backward.isDefEq.respectTransparency false in
/-- An additive functor that preserves acyclicity of bounded-below
flasque complexes computes its right derived functor on every termwise
flasque bounded-below complex. -/
theorem isIso_rightDerivedFunctorPlusUnit_app_of_preserves_acyclic_flasque
    {D : Type v} [Category.{w} D] [Abelian D] [HasDerivedCategory.{z} D]
    [HasDerivedCategory.{z} Y.Modules] (P : Y.Modules ⥤ D) [P.Additive]
    (hP : ∀ (J : CochainComplex Y.Modules ℤ) (m : ℤ) [J.IsStrictlyGE m], J.Acyclic →
      (∀ i, IsFlasqueModule (J.X i)) →
      ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).Acyclic)
    (K : CochainComplex.Plus Y.Modules) (hK : ∀ i, IsFlasqueModule (K.obj.X i)) :
    IsIso (P.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨n, hn⟩ := K.property
  obtain ⟨L, hLn, a, ha⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let L' := (InjectiveObject.ι Y.Modules).mapCochainComplexPlus.obj L
  have ha' : QuasiIso a.hom := ha
  let C := CochainComplex.mappingCone a.hom
  have hC : C.Acyclic := (mappingCone_acyclic_iff a.hom).mpr ha'
  have : L'.obj.IsStrictlyGE n := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι Y.Modules)] at hLn
    exact hLn
  have : C.IsStrictlyGE (n - 1) := by
    constructor
    intro i hi
    rw [notMem_range_embeddingUpIntGE_iff] at hi
    exact (CochainComplex.mappingCone.isZero_X_iff a.hom i).mpr
      ⟨K.obj.isZero_of_isStrictlyGE n (i + 1) (by omega), L'.obj.isZero_of_isStrictlyGE n i (by omega)⟩
  have hC' := hP C (n - 1) hC
    (isFlasqueModule_mappingCone a.hom hK (fun i ↦ by
      let : Injective (L'.obj.X i) := (L.obj.X i).property
      exact isFlasqueModule_of_injective (L'.obj.X i)))
  have hPa : QuasiIso (P.mapCochainComplexPlus.map a).hom :=
    (mappingCone_acyclic_iff _).mp (fun i ↦ (hC' i).of_iso
      (CochainComplex.mappingCone.mapHomologicalComplexIso a.hom P))
  have hQPa : IsIso (DerivedCategory.Plus.Q.map (P.mapCochainComplexPlus.map a)) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso D) _ hPa
  have hQa : IsIso (DerivedCategory.Plus.Q.map a) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso Y.Modules) _ ha
  have hU := isIso_rightDerivedFunctorPlusUnit_app_of_injective P L'
    (fun i ↦ (L.obj.X i).property)
  have hMap : IsIso (P.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a)) :=
    P.rightDerivedFunctorPlus.map_isIso _
  apply (isIso_comp_right_iff _ (P.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a))).1
  have h := P.rightDerivedFunctorPlusUnit.naturality a
  change DerivedCategory.Plus.Q.map (P.mapCochainComplexPlus.map a) ≫
      P.rightDerivedFunctorPlusUnit.app L' = P.rightDerivedFunctorPlusUnit.app K ≫
        P.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a) at h
  rw [← h]
  exact IsIso.comp_isIso' hQPa hU

/-- Arbitrary direct images of bounded-below, termwise flasque complexes
compute their bounded-below derived direct images. -/
theorem isIso_rightDerivedFunctorPlusUnit_app_of_flasque
    [HasDerivedCategory.{z} X.Modules] [HasDerivedCategory.{z} Y.Modules]
    (f : Y ⟶ X) (K : CochainComplex.Plus Y.Modules)
    (hK : ∀ i, IsFlasqueModule (K.obj.X i)) :
    IsIso ((Scheme.Modules.pushforward f).rightDerivedFunctorPlusUnit.app K) :=
  isIso_rightDerivedFunctorPlusUnit_app_of_preserves_acyclic_flasque
    (Scheme.Modules.pushforward f) (fun J m _ hJ hF ↦ acyclic_pushforward_of_flasque f J hJ m hF) K hK

end QtSelection.Geometry.Cohomology
