import QtSelection.Geometry.Cohomology.StructureDirectImage
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Structure-sheaf direct image in the bounded-below derived category

The injective-resolution model agrees with Mathlib's bounded-below right
derived functor.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace QtSelection.Geometry.Cohomology

universe u v w t z

section Extend

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{t} D] [Abelian C] [Abelian D]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

private def mapExtendComponent (F : C ⥤ D) [F.Additive] (K : HomologicalComplex C c) :
    ∀ o : Option ι, F.obj (extend.X K o) ≅ extend.X ((F.mapHomologicalComplex c).obj K) o
  | none => (F.map_isZero (isZero_zero C)).iso (isZero_zero D)
  | some _ => Iso.refl _

/-- An additive functor commutes with extending a complex by zero. -/
def mapExtendIso (F : C ⥤ D) [F.Additive] (K : HomologicalComplex C c) (e : c.Embedding c') :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅ ((F.mapHomologicalComplex c).obj K).extend e := by
  refine HomologicalComplex.Hom.isoOfComponents (fun j ↦ mapExtendComponent F K (e.r j)) ?_
  intro i j _
  change (mapExtendComponent F K (e.r i)).hom ≫
    extend.d ((F.mapHomologicalComplex c).obj K) (e.r i) (e.r j) =
      F.map (extend.d K (e.r i) (e.r j)) ≫ (mapExtendComponent F K (e.r j)).hom
  generalize e.r i = a
  generalize e.r j = b
  cases a <;> cases b
  · exact (F.map_isZero (isZero_zero C)).eq_of_src _ _
  · exact (F.map_isZero (isZero_zero C)).eq_of_src _ _
  · exact (isZero_zero D).eq_of_tgt _ _
  · simp [mapExtendComponent, extend.d, extend.X]

end Extend

variable {X Y : Scheme.{u}} [HasDerivedCategory.{z} X.Modules] [HasDerivedCategory.{z} Y.Modules]

private def structureResolutionPlus (I : InjectiveResolution (structureModule Y)) :
    CochainComplex.Plus (InjectiveObject Y.Modules) := by
  let K : CochainComplex Y.Modules ℤ := I.cocomplex.extend ComplexShape.embeddingUpNat
  let K' : CochainComplex (InjectiveObject Y.Modules) ℤ :=
    liftObjectProperty (isInjective Y.Modules) K (by dsimp [isInjective, K]; infer_instance)
  have : K'.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι Y.Modules)]
    change K.IsStrictlyGE 0
    infer_instance
  exact ⟨K', 0, inferInstance⟩

/-- The ordinary injective-resolution model for `Rf_* 𝒪_Y` computes
Mathlib's bounded-below right derived functor on `𝒪_Y[0]`. -/
def structureDirectImagePlusIso (f : Y ⟶ X) (I : InjectiveResolution (structureModule Y)) :
    DerivedCategory.Plus.ι.obj ((Scheme.Modules.pushforward f).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor Y.Modules 0).obj (structureModule Y))) ≅
        structureDirectImage f I := by
  let F := Scheme.Modules.pushforward f
  let K := (InjectiveObject.ι Y.Modules).mapCochainComplexPlus.obj (structureResolutionPlus I)
  let M : CochainComplex.Plus Y.Modules :=
    ⟨(single Y.Modules (ComplexShape.up ℤ) 0).obj (structureModule Y), 0, inferInstance⟩
  let β := extendSingleIso ComplexShape.embeddingUpNat (structureModule Y) 0 0 rfl
  let γ := extendMap I.ι ComplexShape.embeddingUpNat
  let α : M.obj ⟶ K.obj := β.inv ≫ γ
  let a : M ⟶ K := ObjectProperty.homMk α
  have hα : QuasiIso α := by
    let Q := (DerivedCategory.Q : CochainComplex Y.Modules ℤ ⥤ DerivedCategory Y.Modules)
    have hγ : IsIso (Q.map γ) := (DerivedCategory.isIso_Q_map_iff_quasiIso Y.Modules γ).2
      ((quasiIso_extendMap_iff _ _).2 I.quasiIso)
    apply (DerivedCategory.isIso_Q_map_iff_quasiIso Y.Modules α).1
    change IsIso (Q.map (β.inv ≫ γ))
    rw [Functor.map_comp]
    exact IsIso.comp_isIso' ((Q.mapIso β).symm.isIso_hom) hγ
  letI : IsIso (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map a)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso Y.Modules α).2 hα
  have he : IsIso (DerivedCategory.Plus.Q.map a) :=
    isIso_of_fully_faithful DerivedCategory.Plus.ι _
  let e : (DerivedCategory.Plus.singleFunctor Y.Modules 0).obj (structureModule Y) ≅
      DerivedCategory.Plus.Q.obj K := @asIso _ _ _ _ (DerivedCategory.Plus.Q.map a) he
  let e' : DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj K) ≅
      F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) :=
    asIso (F.rightDerivedFunctorPlusUnit.app K)
  exact DerivedCategory.Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso e ≪≫ e'.symm) ≪≫
    DerivedCategory.Q.mapIso (mapExtendIso F I.cocomplex ComplexShape.embeddingUpNat)

end QtSelection.Geometry.Cohomology
