import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Composition of bounded-below right derived functors

The canonical comparison for a composite is an isomorphism when the
first functor preserves injective objects. This applies to a composite
whose first map is an open immersion.
-/

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace QtSelection.Geometry.Cohomology

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D]
  [HasDerivedCategory E] [EnoughInjectives C]

/-- A termwise injective bounded-below complex computes the right derived
functor. -/
theorem isIso_rightDerivedFunctorPlusUnit_app_of_injective (F : C ⥤ D) [F.Additive]
    (K : CochainComplex.Plus C) (h : ∀ i, Injective (K.obj.X i)) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  let L : CochainComplex.Plus (InjectiveObject C) :=
    ⟨HomologicalComplex.liftObjectProperty (isInjective C) K.obj h, by
      obtain ⟨n, hn⟩ := K.property
      refine ⟨n, ?_⟩
      rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C)]
      exact hn⟩
  exact inferInstanceAs (IsIso (F.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj L)))

/-- An exact additive functor computes its bounded-below right derived
functor on every complex. -/
theorem isIso_rightDerivedFunctorPlusUnit_app_of_exact (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (K : CochainComplex.Plus C) :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨n, hn⟩ := K.property
  obtain ⟨L, _, a, ha⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  have hQa : IsIso (DerivedCategory.Plus.Q.map a) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C) a ha
  have hFa : CochainComplex.Plus.quasiIso D (F.mapCochainComplexPlus.map a) := by
    have : QuasiIso a.hom := ha
    change QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map a.hom)
    infer_instance
  have hQFa : IsIso (DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map a)) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso D) _ hFa
  have hmap : IsIso (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a)) :=
    F.rightDerivedFunctorPlus.map_isIso _
  apply (isIso_comp_right_iff _ (F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map a))).1
  have comm := F.rightDerivedFunctorPlusUnit.naturality a
  change DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map a) ≫
      F.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι C).mapCochainComplexPlus.obj L) =
    F.rightDerivedFunctorPlusUnit.app K ≫ F.rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map a) at comm
  rw [← comm]
  exact IsIso.comp_isIso' hQFa (by infer_instance)

/-- A natural isomorphism of additive functors induces an isomorphism of
their bounded-below right derived functors. -/
def rightDerivedFunctorPlusIsoOfIso {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) :
    F.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus where
  hom := NatTrans.rightDerivedFunctorPlus e.hom
  inv := NatTrans.rightDerivedFunctorPlus e.inv
  hom_inv_id := by rw [← NatTrans.rightDerivedFunctorPlus_comp, e.hom_inv_id,
    NatTrans.rightDerivedFunctorPlus_id]
  inv_hom_id := by rw [← NatTrans.rightDerivedFunctorPlus_comp, e.inv_hom_id,
    NatTrans.rightDerivedFunctorPlus_id]

private def identityDerivedUnit (C : Type*) [Category* C] [Abelian C] [HasDerivedCategory C] :
    (𝟭 C).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ 𝟭 (DerivedCategory.Plus C) := by
  change (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C) ⟶
    DerivedCategory.Plus.Q
  exact 𝟙 _

/-- The bounded-below right derived identity functor is the identity. -/
def rightDerivedFunctorPlusIdentityIso (C : Type*) [Category* C] [Abelian C]
    [HasDerivedCategory C] [EnoughInjectives C] :
    (𝟭 C).rightDerivedFunctorPlus ≅ 𝟭 (DerivedCategory.Plus C) := by
  letI : (𝟭 (DerivedCategory.Plus C)).IsRightDerivedFunctor (identityDerivedUnit C)
      (CochainComplex.Plus.quasiIso C) :=
    (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus (𝟭 C)).isRightDerivedFunctor_of_isIso
      (identityDerivedUnit C) (fun _ ↦ by change IsIso (𝟙 _); infer_instance)
  exact rightDerivedUnique _ _ (𝟭 C).rightDerivedFunctorPlusUnit (identityDerivedUnit C)
    (CochainComplex.Plus.quasiIso C)

@[reassoc]
theorem rightDerivedFunctorPlusIdentityIso_fac_app (C : Type*) [Category* C] [Abelian C]
    [HasDerivedCategory C] [EnoughInjectives C] (K : CochainComplex.Plus C) :
    (𝟭 C).rightDerivedFunctorPlusUnit.app K ≫
        (rightDerivedFunctorPlusIdentityIso C).hom.app (DerivedCategory.Plus.Q.obj K) =
      𝟙 (DerivedCategory.Plus.Q.obj K) := by
  have hfac := rightDerivedNatTrans_app (𝟭 C).rightDerivedFunctorPlus (𝟭 _)
    (𝟭 C).rightDerivedFunctorPlusUnit (identityDerivedUnit C)
    (CochainComplex.Plus.quasiIso C) (𝟙 _) K
  simpa only [rightDerivedFunctorPlusIdentityIso, rightDerivedNatIso_hom, identityDerivedUnit,
    id_eq, Iso.refl_hom, NatTrans.id_app, Category.id_comp] using hfac

variable [EnoughInjectives D] (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

private def derivedCompUnit : (F ⋙ G).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
    DerivedCategory.Plus.Q ⋙ (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus) := by
  change F.mapCochainComplexPlus ⋙ (G.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⟶ _
  exact whiskerLeft _ G.rightDerivedFunctorPlusUnit ≫ (associator _ _ _).inv ≫
    whiskerRight F.rightDerivedFunctorPlusUnit _ ≫ (associator _ _ _).hom

/-- A comparison with a composite is an isomorphism when the second derived
unit is invertible on images of termwise injective complexes. -/
def rightDerivedFunctorPlusCompIsoOfUnit
    (h : ∀ K : CochainComplex.Plus C, (∀ i, Injective (K.obj.X i)) →
      IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K))) :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus := by
  letI : (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (derivedCompUnit F G) (CochainComplex.Plus.quasiIso C) := by
    apply (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus
      (F ⋙ G)).isRightDerivedFunctor_of_isIso
    intro L
    let K := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
    have hG : IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K)) :=
      h K (fun i ↦ (L.obj.X i).property)
    have hF : IsIso (G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K)) :=
      inferInstanceAs (IsIso (G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι C).mapCochainComplexPlus.obj L))))
    simpa only [derivedCompUnit, id_eq, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
      associator_inv_app, associator_hom_app, Category.comp_id, Category.id_comp,
      CochainComplex.Plus.localizerMorphism_functor]
      using IsIso.comp_isIso' hG hF
  exact rightDerivedUnique _ _ (F ⋙ G).rightDerivedFunctorPlusUnit (derivedCompUnit F G)
    (CochainComplex.Plus.quasiIso C)

@[reassoc]
theorem rightDerivedFunctorPlusCompIsoOfUnit_fac_app
    (h : ∀ K : CochainComplex.Plus C, (∀ i, Injective (K.obj.X i)) →
      IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K)))
    (K : CochainComplex.Plus C) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
        (rightDerivedFunctorPlusCompIsoOfUnit F G h).hom.app (DerivedCategory.Plus.Q.obj K) =
      G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  have hfac := rightDerivedNatTrans_app (F ⋙ G).rightDerivedFunctorPlus
    (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus)
    (F ⋙ G).rightDerivedFunctorPlusUnit (derivedCompUnit F G)
    (CochainComplex.Plus.quasiIso C) (𝟙 _) K
  simpa only [rightDerivedFunctorPlusCompIsoOfUnit, rightDerivedNatIso_hom, derivedCompUnit,
    id_eq, Iso.refl_hom, NatTrans.comp_app, NatTrans.id_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
    associator_inv_app, Category.comp_id, Category.id_comp] using hfac

/-- Bounded-below right deriving commutes with composition when the first
functor preserves injective objects. -/
def rightDerivedFunctorPlusCompIso [F.PreservesInjectiveObjects] :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  rightDerivedFunctorPlusCompIsoOfUnit F G (fun K h ↦
    isIso_rightDerivedFunctorPlusUnit_app_of_injective G _ (fun i ↦ by
      change Injective (F.obj (K.obj.X i))
      exact F.injective_obj_of_injective (h i)))

/-- Bounded-below right deriving commutes with composition when the second
functor is exact. -/
def rightDerivedFunctorPlusCompIsoOfExact [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  rightDerivedFunctorPlusCompIsoOfUnit F G (fun K _ ↦
    isIso_rightDerivedFunctorPlusUnit_app_of_exact G (F.mapCochainComplexPlus.obj K))

end QtSelection.Geometry.Cohomology
