import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# Left derivation commutes with exact postcomposition
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character


variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]
variable [HasProjectiveResolutions C]
variable (F : C ⥤ D) [F.Additive]
variable (G : D ⥤ E) [G.Additive] [G.PreservesHomology]

local notation "shape" => ComplexShape.down ℕ

/-- Applying an exact functor to a chain complex carries its homology to
the homology of the image complex. -/
def homologyPostcompIso (d : ℕ) :
    G.mapHomologicalComplex shape ⋙ HomologicalComplex.homologyFunctor E shape d ≅
      HomologicalComplex.homologyFunctor D shape d ⋙ G :=
  NatIso.ofComponents (fun K ↦ (K.sc d).mapHomologyIso G)
    (fun f ↦ ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor D shape d).map f) G)

/-- The termwise comparison on homology for postcomposition of functors. -/
def postcompHomologyIso (d : ℕ) :
    (F ⋙ G).mapHomologicalComplex shape ⋙ HomologicalComplex.homologyFunctor E shape d ≅
      (F.mapHomologicalComplex shape ⋙ HomologicalComplex.homologyFunctor D shape d) ⋙ G :=
  Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) shape).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (homologyPostcompIso G d) ≪≫
    (Functor.associator _ _ _).symm

/-- The postcomposition comparison computes the image of the homology of a
projective resolution under the exact functor. -/
def leftDerivedPostcompIsoAt {X : C} (P : ProjectiveResolution X) (d : ℕ) :
    ((F ⋙ G).leftDerived d).obj X ≅ G.obj ((F.leftDerived d).obj X) :=
  P.isoLeftDerivedObj (F ⋙ G) d ≪≫
    (postcompHomologyIso F G d).app P.complex ≪≫ G.mapIso (P.isoLeftDerivedObj F d).symm

private theorem leftDerivedPostcompIsoAt_hom_comp {X : C} (P : ProjectiveResolution X) (d : ℕ) :
    (leftDerivedPostcompIsoAt F G P d).hom ≫ G.map (P.isoLeftDerivedObj F d).hom =
      (P.isoLeftDerivedObj (F ⋙ G) d).hom ≫ (postcompHomologyIso F G d).hom.app P.complex := by
  let e := (G.mapIso (P.isoLeftDerivedObj F d))
  change ((_ ≫ _ ≫ e.inv) ≫ e.hom) = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem leftDerivedPostcompIsoAt_naturality {X Y : C} (P : ProjectiveResolution X)
    (Q : ProjectiveResolution Y) (f : X ⟶ Y) (d : ℕ) :
    ((F ⋙ G).leftDerived d).map f ≫ (leftDerivedPostcompIsoAt F G Q d).hom =
      (leftDerivedPostcompIsoAt F G P d).hom ≫ G.map ((F.leftDerived d).map f) := by
  let φ := ProjectiveResolution.lift f P Q
  let H₁ := (F ⋙ G).mapHomologicalComplex shape ⋙ HomologicalComplex.homologyFunctor E shape d
  let H₂ := F.mapHomologicalComplex shape ⋙ HomologicalComplex.homologyFunctor D shape d
  let α := postcompHomologyIso F G d
  let eP := P.isoLeftDerivedObj (F ⋙ G) d
  let eQ := Q.isoLeftDerivedObj (F ⋙ G) d
  let eP' := G.map (P.isoLeftDerivedObj F d).hom
  let eQ' := G.map (Q.isoLeftDerivedObj F d).hom
  let kP := (leftDerivedPostcompIsoAt F G P d).hom
  let kQ := (leftDerivedPostcompIsoAt F G Q d).hom
  let f₁ := ((F ⋙ G).leftDerived d).map f
  let f₂ := G.map ((F.leftDerived d).map f)
  have hφ : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f := ProjectiveResolution.lift_commutes_zero f P Q
  have h₁ : f₁ ≫ eQ.hom = eP.hom ≫ H₁.map φ :=
    ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P Q φ hφ (F ⋙ G) d
  have h₂ : f₂ ≫ eQ' = eP' ≫ G.map (H₂.map φ) := by
    change G.map ((F.leftDerived d).map f) ≫ G.map (Q.isoLeftDerivedObj F d).hom = _
    rw [← G.map_comp, ← G.map_comp,
      ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P Q φ hφ F d]
  have hP : kP ≫ eP' = eP.hom ≫ α.hom.app P.complex := leftDerivedPostcompIsoAt_hom_comp F G P d
  have hQ : kQ ≫ eQ' = eQ.hom ≫ α.hom.app Q.complex := leftDerivedPostcompIsoAt_hom_comp F G Q d
  have hα : H₁.map φ ≫ α.hom.app Q.complex = α.hom.app P.complex ≫ G.map (H₂.map φ) :=
    α.hom.naturality φ
  have : Mono eQ' := inferInstanceAs (Mono (G.map (Q.isoLeftDerivedObj F d).hom))
  change f₁ ≫ kQ = kP ≫ f₂
  apply (cancel_mono eQ').mp
  calc
    (f₁ ≫ kQ) ≫ eQ' = f₁ ≫ (kQ ≫ eQ') := Category.assoc _ _ _
    _ = (f₁ ≫ eQ.hom) ≫ α.hom.app Q.complex := by rw [hQ, Category.assoc]
    _ = eP.hom ≫ (H₁.map φ ≫ α.hom.app Q.complex) := by rw [h₁, Category.assoc]
    _ = (kP ≫ eP') ≫ G.map (H₂.map φ) := by rw [hα, hP, Category.assoc]
    _ = (kP ≫ f₂) ≫ eQ' := by simp only [Category.assoc, h₂]

/-- Exact postcomposition commutes with all left derived functors. -/
def leftDerivedPostcompIso (d : ℕ) :
    (F ⋙ G).leftDerived d ≅ F.leftDerived d ⋙ G :=
  NatIso.ofComponents (fun X ↦ leftDerivedPostcompIsoAt F G (projectiveResolution X) d)
    (fun f ↦ leftDerivedPostcompIsoAt_naturality F G _ _ f d)

/-- The natural comparison can be computed by any projective resolution. -/
theorem leftDerivedPostcompIso_app_eq {X : C} (P : ProjectiveResolution X) (d : ℕ) :
    (leftDerivedPostcompIso F G d).app X = leftDerivedPostcompIsoAt F G P d := by
  apply Iso.ext
  have e := leftDerivedPostcompIsoAt_naturality F G (projectiveResolution X) P (𝟙 X) d
  simpa [leftDerivedPostcompIso] using e.symm

/-- The natural postcomposition comparison on a chosen resolution is the
termwise comparison on homology. -/
@[reassoc]
theorem leftDerivedPostcompIso_hom_comp {X : C} (P : ProjectiveResolution X) (d : ℕ) :
    (leftDerivedPostcompIso F G d).hom.app X ≫ G.map (P.isoLeftDerivedObj F d).hom =
      (P.isoLeftDerivedObj (F ⋙ G) d).hom ≫ (postcompHomologyIso F G d).hom.app P.complex := by
  change ((leftDerivedPostcompIso F G d).app X).hom ≫ G.map (P.isoLeftDerivedObj F d).hom = _
  rw [leftDerivedPostcompIso_app_eq]
  exact leftDerivedPostcompIsoAt_hom_comp F G P d

end QtSelection.Geometry.Character
