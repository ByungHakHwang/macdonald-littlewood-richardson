import QtSelection.Geometry.Cohomology.HigherDirectImageLocalVanishing
import QtSelection.Geometry.Cohomology.OpenRestrictionInjective

/-!
# Derived sections and open restriction

Restriction along an open immersion is exact and preserves injectives. The
same resolution therefore computes the cohomology of the restricted module
and the cohomology of the original module on the image open.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HomologicalComplex

namespace QtSelection.Geometry.Cohomology

universe u

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

set_option backward.isDefEq.respectTransparency false in
private def restrictedInjectiveResolution (F : X.Modules) (I : InjectiveResolution F) :
    InjectiveResolution (F.restrict j) := by
  let R := Scheme.Modules.restrictFunctor j
  let : R.Additive := restrictFunctor_additive j
  let : R.PreservesHomology := inferInstance
  let C := R.mapHomologicalComplex (ComplexShape.up ℕ)
  let e := (singleMapHomologicalComplex R (ComplexShape.up ℕ) 0).app F
  refine {
    cocomplex := C.obj I.cocomplex
    injective := fun n ↦ ?_
    ι := e.inv ≫ C.map I.ι
    quasiIso := ?_
  }
  · change Injective (R.obj (I.cocomplex.X n))
    exact Functor.injective_obj _ _
  · have : QuasiIso (C.map I.ι) := by
      change QuasiIso ((R.mapHomologicalComplex _).map I.ι)
      infer_instance
    infer_instance

set_option backward.isDefEq.respectTransparency false in
private def sectionsRestrictionIso (V : Y.Opens) :
    Scheme.Modules.restrictFunctor j ⋙ secF Y.ringCatSheaf V ≅
      secF X.ringCatSheaf (j ''ᵁ V) :=
  NatIso.ofComponents (fun F ↦ F.restrictAppIso j V) (fun _ ↦ rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Cohomology of a restricted module over an open equals the ambient
cohomology over its image. -/
def hgroupOpenRestrictionIso (F : X.Modules) (V : Y.Opens) (n : ℕ) :
    Hgroup Y.ringCatSheaf V n (F.restrict j) ≅
      Hgroup X.ringCatSheaf (j ''ᵁ V) n F := by
  let I := InjectiveResolution.of F
  let J := restrictedInjectiveResolution j F I
  let E := secF Y.ringCatSheaf V
  let G := secF X.ringCatSheaf (j ''ᵁ V)
  let : E.Additive := secFAdditive Y.ringCatSheaf V
  let : G.Additive := secFAdditive X.ringCatSheaf (j ''ᵁ V)
  let e := (Functor.mapHomologicalComplexCompIso (sectionsRestrictionIso j V)
    (ComplexShape.up ℕ)).app I.cocomplex
  exact J.isoRightDerivedObj E n ≪≫
    (homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) n).mapIso e ≪≫
    (I.isoRightDerivedObj G n).symm

/-- Cofinal vanishing of cohomology of the ambient coefficient module on
intersections with an open implies higher direct-image vanishing for its restriction. -/
theorem isZero_rightDerivedOpenPushforward_of_localAmbientSectionVanishing
    (W : X.Opens) (F : X.Modules) (n : ℕ)
    (h : ∀ (U : X.Opens) (x : X), x ∈ U →
      ∃ (V : X.Opens), V ≤ U ∧ x ∈ V ∧ IsZero (Hgroup X.ringCatSheaf (W ⊓ V) n F)) :
    IsZero (((Scheme.Modules.pushforward W.ι).rightDerived n).obj (F.restrict W.ι)) := by
  apply isZero_rightDerivedPushforward_of_localSectionVanishing W.ι _ n
  intro U x hx
  obtain ⟨V, hVU, hxV, hV⟩ := h U x hx
  refine ⟨V, hVU, hxV, ?_⟩
  have e := hgroupOpenRestrictionIso W.ι F (W.ι ⁻¹ᵁ V) n
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at e
  exact hV.of_iso e

/-- Cofinal ambient structure-sheaf cohomology vanishing gives the
corresponding vanishing of the actual higher direct image from the open. -/
theorem isZero_rightDerivedOpenStructurePushforward_of_localAmbientSectionVanishing
    (W : X.Opens) (n : ℕ)
    (h : ∀ (U : X.Opens) (x : X), x ∈ U → ∃ (V : X.Opens), V ≤ U ∧ x ∈ V ∧
      IsZero (Hgroup X.ringCatSheaf (W ⊓ V) n (SheafOfModules.unit X.ringCatSheaf))) :
    IsZero (((Scheme.Modules.pushforward W.ι).rightDerived n).obj
      (SheafOfModules.unit W.toScheme.ringCatSheaf)) :=
  (isZero_rightDerivedOpenPushforward_of_localAmbientSectionVanishing W _ n h).of_iso
    (((Scheme.Modules.pushforward W.ι).rightDerived n).mapIso (Scheme.Modules.restrictUnitIso W.ι).symm)

end QtSelection.Geometry.Cohomology
