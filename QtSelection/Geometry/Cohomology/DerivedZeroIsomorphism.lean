import QtSelection.Geometry.Cohomology.DerivedComposition
import QtSelection.Geometry.Cohomology.StructureDirectImagePlus

/-!
# Degree zero of a derived natural transformation

For additive left-exact functors, a natural transformation which is an
isomorphism at an object is still an isomorphism on degree-zero cohomology
after bounded-below right derivation at that object in degree zero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace QtSelection.Geometry.Cohomology

section

universe u v w z

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{z} D]
  [Abelian C] [Abelian D]

private abbrev extendedResolution {M : C} (I : InjectiveResolution M) :=
  I.cocomplex.extend ComplexShape.embeddingUpNat

private def extendedTermIso (F : C ⥤ D) [F.Additive] (K : CochainComplex C ℕ) :
    ∀ q : Option ℕ, F.obj (extend.X K q) ≅
      extend.X ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) q
  | none => (F.map_isZero (isZero_zero C)).iso (isZero_zero D)
  | some _ => Iso.refl _

private def extendedMapIso (F : C ⥤ D) [F.Additive] (K : CochainComplex C ℕ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.extend ComplexShape.embeddingUpNat) ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).extend ComplexShape.embeddingUpNat := by
  refine Hom.isoOfComponents (fun i ↦ extendedTermIso F K (ComplexShape.embeddingUpNat.r i)) ?_
  intro i j _
  change (extendedTermIso F K _).hom ≫
    extend.d _ (ComplexShape.embeddingUpNat.r i) (ComplexShape.embeddingUpNat.r j) =
      F.map (extend.d K (ComplexShape.embeddingUpNat.r i) (ComplexShape.embeddingUpNat.r j)) ≫
        (extendedTermIso F K _).hom
  generalize ComplexShape.embeddingUpNat.r i = a
  generalize ComplexShape.embeddingUpNat.r j = b
  cases a <;> cases b
  · exact (F.map_isZero (isZero_zero C)).eq_of_src _ _
  · exact (F.map_isZero (isZero_zero C)).eq_of_src _ _
  · exact (isZero_zero D).eq_of_tgt _ _
  · simp [extendedTermIso, extend.d, extend.X]

private theorem extendedTermIso_naturality
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) (K : CochainComplex C ℕ) (q : Option ℕ) :
    α.app (extend.X K q) ≫ (extendedTermIso G K q).hom =
      (extendedTermIso F K q).hom ≫
        extend.mapX ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app K) q := by
  cases q with
  | none => exact (F.map_isZero (isZero_zero C)).eq_of_src _ _
  | some j => simp [extendedTermIso, extend.mapX, extend.X]

private theorem extendedMapIso_naturality
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) (K : CochainComplex C ℕ) :
    (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app
        (K.extend ComplexShape.embeddingUpNat) ≫ (extendedMapIso G K).hom =
    (extendedMapIso F K).hom ≫
      extendMap ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app K)
        ComplexShape.embeddingUpNat := by
  ext i
  exact extendedTermIso_naturality α K (ComplexShape.embeddingUpNat.r i)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_homologyMap_zero_of_resolution
    {F G : C ⥤ D} [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (α : F ⟶ G) {M : C} (hα : IsIso (α.app M)) (I : InjectiveResolution M) :
    IsIso (homologyMap ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app
      (extendedResolution I)) 0) := by
  let K := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let L := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let φ : K ⟶ L := (NatTrans.mapHomologicalComplex α _).app I.cocomplex
  have hc : I.toRightDerivedZero' F ≫ cyclesMap φ 0 = α.app M ≫ I.toRightDerivedZero' G := by
    apply (cancel_mono (L.iCycles 0)).1
    rw [Category.assoc, cyclesMap_i, ← Category.assoc, I.toRightDerivedZero'_comp_iCycles,
      Category.assoc, I.toRightDerivedZero'_comp_iCycles]
    exact α.naturality (I.ι.f 0)
  have : IsIso (cyclesMap φ 0) := by
    rw [← isIso_comp_left_iff (I.toRightDerivedZero' F), hc]
    infer_instance
  have hφ : IsIso (homologyMap φ 0) := by
    rw [← isIso_comp_left_iff (K.homologyπ 0), homologyπ_naturality]
    infer_instance
  let H := homologyFunctor D (ComplexShape.up ℤ) (0 : ℤ)
  have hφE : IsIso (H.map (extendMap φ ComplexShape.embeddingUpNat)) := by
    change IsIso (homologyMap (extendMap φ ComplexShape.embeddingUpNat) 0)
    apply (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    exact (quasiIsoAt_extendMap_iff (φ := φ) ComplexShape.embeddingUpNat
      (j := 0) (j' := 0) rfl).2 ((quasiIsoAt_iff_isIso_homologyMap _ _).2 hφ)
  have e := congrArg H.map (extendedMapIso_naturality α I.cocomplex)
  rw [H.map_comp, H.map_comp] at e
  change IsIso (H.map _)
  rw [← isIso_comp_right_iff _ (H.map (extendedMapIso G I.cocomplex).hom), e]
  exact IsIso.comp_isIso' (H.map_isIso (extendedMapIso F I.cocomplex).hom) hφE

variable [EnoughInjectives C] [HasDerivedCategory C] [HasDerivedCategory D]

set_option backward.isDefEq.respectTransparency false in
/-- A pointwise isomorphism between additive left-exact functors induces an
isomorphism in degree zero of the right-derived image of that object. -/
theorem isIso_homologyZero_map_rightDerivedFunctorPlus
    {F G : C ⥤ D} [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (α : F ⟶ G) (M : C) (hα : IsIso (α.app M)) :
    IsIso ((DerivedCategory.Plus.homologyFunctor D 0).map
      (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj M))) := by
  let I := injectiveResolution M
  let L : CochainComplex.Plus C := ⟨extendedResolution I, 0, inferInstance⟩
  let K : CochainComplex.Plus C := ⟨(single C (ComplexShape.up ℤ) 0).obj M, 0, inferInstance⟩
  let a : K ⟶ L := ObjectProperty.homMk
    ((extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl).inv ≫
      extendMap I.ι ComplexShape.embeddingUpNat)
  let Q := (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C)
  let H := DerivedCategory.Plus.homologyFunctor D 0
  have ha : CochainComplex.Plus.quasiIso C a := by
    change QuasiIso ((extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl).inv ≫
      extendMap I.ι ComplexShape.embeddingUpNat)
    have : QuasiIso (extendMap I.ι ComplexShape.embeddingUpNat) :=
      (quasiIso_extendMap_iff _ _).2 I.quasiIso
    infer_instance
  have : IsIso (Q.map a) := Localization.inverts Q (CochainComplex.Plus.quasiIso C) a ha
  have hinj (i : ℤ) : Injective (L.obj.X i) := by change Injective ((extendedResolution I).X i); infer_instance
  have hF : IsIso (F.rightDerivedFunctorPlusUnit.app L) :=
    isIso_rightDerivedFunctorPlusUnit_app_of_injective F L hinj
  have hG : IsIso (G.rightDerivedFunctorPlusUnit.app L) :=
    isIso_rightDerivedFunctorPlusUnit_app_of_injective G L hinj
  let ψ := α.mapCochainComplexPlus.app L
  have hψ : IsIso (H.map (DerivedCategory.Plus.Q.map ψ)) := by
    let e := DerivedCategory.homologyFunctorFactors D (0 : ℤ)
    have hh := e.hom.naturality ψ.hom
    change H.map (DerivedCategory.Plus.Q.map ψ) ≫ e.hom.app _ =
      e.hom.app _ ≫ homologyMap ψ.hom 0 at hh
    have : IsIso (homologyMap ψ.hom 0) := isIso_homologyMap_zero_of_resolution α hα I
    rw [← isIso_comp_right_iff _ (e.hom.app _), hh]
    infer_instance
  have hF' : IsIso (H.map (F.rightDerivedFunctorPlusUnit.app L)) := H.map_isIso _
  have hG' : IsIso (H.map (G.rightDerivedFunctorPlusUnit.app L)) := H.map_isIso _
  have : IsIso (H.map (α.rightDerivedFunctorPlus.app (Q.obj L))) := by
    rw [← isIso_comp_left_iff (H.map (F.rightDerivedFunctorPlusUnit.app L)), ← H.map_comp,
      α.rightDerivedFunctorPlus_fac_app, H.map_comp]
    exact IsIso.comp_isIso' hψ hG'
  have hn := congrArg H.map (α.rightDerivedFunctorPlus.naturality (Q.map a))
  rw [H.map_comp, H.map_comp] at hn
  change IsIso (H.map (α.rightDerivedFunctorPlus.app (Q.obj K)))
  rw [← isIso_comp_right_iff _ (H.map (G.rightDerivedFunctorPlus.map (Q.map a))), ← hn]
  infer_instance

end

end QtSelection.Geometry.Cohomology
