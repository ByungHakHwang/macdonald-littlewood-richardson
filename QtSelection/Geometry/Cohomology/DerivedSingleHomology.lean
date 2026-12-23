import QtSelection.Geometry.Cohomology.StructureDirectImagePlus

/-!
# Homology of bounded-below derived functors at a single object

For an additive functor on an abelian category, the bounded-below
derived image of an object in degree zero computes the ordinary
right derived objects in nonnegative degrees.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace QtSelection.Geometry.Cohomology

universe u v w t z

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{t} D] [Abelian C] [Abelian D]
  [HasDerivedCategory.{z} C] [HasDerivedCategory.{z} D] [EnoughInjectives C]

/-- The ordinary injective-resolution model computes the bounded-below
derived functor on the single complex in degree zero. -/
def rightDerivedFunctorPlusSingleIso (F : C ⥤ D) [F.Additive]
    {M : C} (I : InjectiveResolution M) :
    DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor C 0).obj M)) ≅
      DerivedCategory.Q.obj (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        I.cocomplex).extend ComplexShape.embeddingUpNat) := by
  let L : CochainComplex C ℤ := I.cocomplex.extend ComplexShape.embeddingUpNat
  let L' : CochainComplex (InjectiveObject C) ℤ :=
    liftObjectProperty (isInjective C) L (by dsimp [isInjective, L]; infer_instance)
  have hL : L'.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C)]
    change L.IsStrictlyGE 0
    infer_instance
  let Lplus : CochainComplex.Plus (InjectiveObject C) := ⟨L', 0, hL⟩
  let K := (InjectiveObject.ι C).mapCochainComplexPlus.obj Lplus
  let Mplus : CochainComplex.Plus C :=
    ⟨(single C (ComplexShape.up ℤ) 0).obj M, 0, inferInstance⟩
  let β := extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl
  let γ := extendMap I.ι ComplexShape.embeddingUpNat
  let α : Mplus.obj ⟶ K.obj := β.inv ≫ γ
  let a : Mplus ⟶ K := ObjectProperty.homMk α
  have hα : QuasiIso α := by
    let Q := (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
    have hγ : IsIso (Q.map γ) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso C γ).2 ((quasiIso_extendMap_iff _ _).2 I.quasiIso)
    apply (DerivedCategory.isIso_Q_map_iff_quasiIso C α).1
    change IsIso (Q.map (β.inv ≫ γ))
    rw [Functor.map_comp]
    exact IsIso.comp_isIso' ((Q.mapIso β).symm.isIso_hom) hγ
  letI : IsIso (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map a)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso C α).2 hα
  have he : IsIso (DerivedCategory.Plus.Q.map a) :=
    isIso_of_fully_faithful DerivedCategory.Plus.ι _
  let e : (DerivedCategory.Plus.singleFunctor C 0).obj M ≅
      DerivedCategory.Plus.Q.obj K := @asIso _ _ _ _ (DerivedCategory.Plus.Q.map a) he
  let e' : DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj K) ≅
      F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) :=
    asIso (F.rightDerivedFunctorPlusUnit.app K)
  exact DerivedCategory.Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso e ≪≫ e'.symm) ≪≫
    DerivedCategory.Q.mapIso (mapExtendIso F I.cocomplex ComplexShape.embeddingUpNat)

/-- Nonnegative homology of the derived image of a single object agrees
with the ordinary right derived functor. -/
def rightDerivedFunctorPlusSingleHomologyIso (F : C ⥤ D) [F.Additive] (M : C) (i : ℕ) :
    (DerivedCategory.Plus.homologyFunctor D (i : ℤ)).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj M)) ≅
      (F.rightDerived i).obj M := by
  let I := injectiveResolution M
  exact (DerivedCategory.homologyFunctor D (i : ℤ)).mapIso (rightDerivedFunctorPlusSingleIso F I) ≪≫
    (DerivedCategory.homologyFunctorFactors D (i : ℤ)).app _ ≪≫
    extendHomologyIso _ ComplexShape.embeddingUpNat (j := i) rfl ≪≫
    (I.isoRightDerivedObj F i).symm

end QtSelection.Geometry.Cohomology
