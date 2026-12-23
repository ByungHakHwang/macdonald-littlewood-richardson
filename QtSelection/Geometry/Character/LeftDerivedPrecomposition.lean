import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# Left derivation after an exact projective-preserving change of category
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character

set_option backward.isDefEq.respectTransparency false

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]
variable [HasProjectiveResolutions C] [HasProjectiveResolutions D]
variable (F : C ⥤ D) [F.Additive] [F.PreservesProjectiveObjects] [F.PreservesHomology]
variable (G : D ⥤ E) [G.Additive]

local notation "shape" => ComplexShape.down ℕ

omit [HasProjectiveResolutions C] [HasProjectiveResolutions D] in
/-- The augmentation of the transported projective resolution is the image
of the original augmentation in degree zero. -/
theorem mapProjectiveResolution_π_f_zero {X : C} (P : ProjectiveResolution X) :
    (F.mapProjectiveResolution P).π.f 0 = F.map (P.π.f 0) := by
  simp [Functor.mapProjectiveResolution_π]

/-- An exact functor preserving projectives transports the chosen projective
resolution used to compute the derived functor. -/
def leftDerivedPrecompIsoAt {X : C} (P : ProjectiveResolution X) (d : ℕ) :
    ((F ⋙ G).leftDerived d).obj X ≅ (G.leftDerived d).obj (F.obj X) :=
  P.isoLeftDerivedObj (F ⋙ G) d ≪≫
    (HomologicalComplex.homologyFunctor E shape d).mapIso
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) shape).app P.complex).symm ≪≫
    ((F.mapProjectiveResolution P).isoLeftDerivedObj G d).symm

@[reassoc]
theorem leftDerivedPrecompIsoAt_hom_comp {X : C} (P : ProjectiveResolution X) (d : ℕ) :
    (leftDerivedPrecompIsoAt F G P d).hom ≫ ((F.mapProjectiveResolution P).isoLeftDerivedObj G d).hom =
      (P.isoLeftDerivedObj (F ⋙ G) d).hom ≫
        (HomologicalComplex.homologyFunctor E shape d).map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) shape).inv.app P.complex) := by
  simp only [leftDerivedPrecompIsoAt, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

@[reassoc]
theorem leftDerivedPrecompIsoAt_naturality {X Y : C} (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (f : X ⟶ Y) (d : ℕ) :
    ((F ⋙ G).leftDerived d).map f ≫ (leftDerivedPrecompIsoAt F G Q d).hom =
      (leftDerivedPrecompIsoAt F G P d).hom ≫ (G.leftDerived d).map (F.map f) := by
  let φ := ProjectiveResolution.lift f P Q
  let FF := F.mapHomologicalComplex shape
  let GG := G.mapHomologicalComplex shape
  let FG := (F ⋙ G).mapHomologicalComplex shape
  let H := HomologicalComplex.homologyFunctor E shape d
  let α := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) shape
  have hφ : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f := ProjectiveResolution.lift_commutes_zero f P Q
  have hFφ : (FF.map φ).f 0 ≫ (F.mapProjectiveResolution Q).π.f 0 =
      (F.mapProjectiveResolution P).π.f 0 ≫ F.map f := by
    rw [mapProjectiveResolution_π_f_zero, mapProjectiveResolution_π_f_zero]
    change F.map (φ.f 0) ≫ F.map (Q.π.f 0) = F.map (P.π.f 0) ≫ F.map f
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map hφ
  have hα : H.map (FG.map φ) ≫ H.map (α.inv.app Q.complex) =
      H.map (α.inv.app P.complex) ≫ H.map (GG.map (FF.map φ)) := by
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg (fun g ↦ H.map g) (α.inv.naturality φ)
  let eP := P.isoLeftDerivedObj (F ⋙ G) d
  let eQ := Q.isoLeftDerivedObj (F ⋙ G) d
  let eP' := (F.mapProjectiveResolution P).isoLeftDerivedObj G d
  let eQ' := (F.mapProjectiveResolution Q).isoLeftDerivedObj G d
  let kP := (leftDerivedPrecompIsoAt F G P d).hom
  let kQ := (leftDerivedPrecompIsoAt F G Q d).hom
  let f₁ := ((F ⋙ G).leftDerived d).map f
  let f₂ := (G.leftDerived d).map (F.map f)
  have h₁ : f₁ ≫ eQ.hom = eP.hom ≫ H.map (FG.map φ) :=
    ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P Q φ hφ (F ⋙ G) d
  have h₂ : f₂ ≫ eQ'.hom = eP'.hom ≫ H.map (GG.map (FF.map φ)) :=
    ProjectiveResolution.isoLeftDerivedObj_hom_naturality (F.map f)
      (F.mapProjectiveResolution P) (F.mapProjectiveResolution Q) (FF.map φ) hFφ G d
  have hP : kP ≫ eP'.hom = eP.hom ≫ H.map (α.inv.app P.complex) :=
    leftDerivedPrecompIsoAt_hom_comp F G P d
  have hQ : kQ ≫ eQ'.hom = eQ.hom ≫ H.map (α.inv.app Q.complex) :=
    leftDerivedPrecompIsoAt_hom_comp F G Q d
  change f₁ ≫ kQ = kP ≫ f₂
  apply (cancel_mono eQ'.hom).mp
  calc
    (f₁ ≫ kQ) ≫ eQ'.hom = f₁ ≫ (kQ ≫ eQ'.hom) := Category.assoc _ _ _
    _ = (f₁ ≫ eQ.hom) ≫ H.map (α.inv.app Q.complex) := by rw [hQ, Category.assoc]
    _ = eP.hom ≫ (H.map (FG.map φ) ≫ H.map (α.inv.app Q.complex)) := by rw [h₁, Category.assoc]
    _ = (kP ≫ eP'.hom) ≫ H.map (GG.map (FF.map φ)) := by rw [hα, hP, Category.assoc]
    _ = (kP ≫ f₂) ≫ eQ'.hom := by simp only [Category.assoc, h₂]

/-- Derived precomposition commutes with exact functors preserving
projective objects. -/
def leftDerivedPrecompIso (d : ℕ) :
    (F ⋙ G).leftDerived d ≅ F ⋙ G.leftDerived d :=
  NatIso.ofComponents (fun X ↦ leftDerivedPrecompIsoAt F G (projectiveResolution X) d)
    (fun f ↦ leftDerivedPrecompIsoAt_naturality F G _ _ f d)

/-- The natural comparison is computed by any projective resolution. -/
theorem leftDerivedPrecompIso_app_eq {X : C} (P : ProjectiveResolution X) (d : ℕ) :
    (leftDerivedPrecompIso F G d).app X = leftDerivedPrecompIsoAt F G P d := by
  apply Iso.ext
  have e := leftDerivedPrecompIsoAt_naturality F G (projectiveResolution X) P (𝟙 X) d
  simpa [leftDerivedPrecompIso] using e.symm

end QtSelection.Geometry.Character
