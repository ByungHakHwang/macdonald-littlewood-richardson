import QtSelection.Geometry.Character.LeftDerivedPrecomposition

/-!
# Computing the derived comparison under a change of category
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character

set_option backward.isDefEq.respectTransparency false

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]
variable [HasProjectiveResolutions C] [HasProjectiveResolutions D]
variable (F : C ⥤ E) [F.Additive]
variable (T : C ⥤ D) [T.Additive] [T.PreservesProjectiveObjects] [T.PreservesHomology]
variable (G : D ⥤ E) [G.Additive]
variable (a : F ≅ T ⋙ G) (d : ℕ)

local notation "shape" => ComplexShape.down ℕ

/-- The natural comparison obtained by deriving the given isomorphism and
using the exact change of category on the projective resolution. -/
def leftDerivedTransportIso : F.leftDerived d ≅ T ⋙ G.leftDerived d :=
  let b : F.leftDerived d ≅ (T ⋙ G).leftDerived d :=
    { hom := NatTrans.leftDerived a.hom d
      inv := NatTrans.leftDerived a.inv d
      hom_inv_id := by rw [← NatTrans.leftDerived_comp, a.hom_inv_id, NatTrans.leftDerived_id]
      inv_hom_id := by rw [← NatTrans.leftDerived_comp, a.inv_hom_id, NatTrans.leftDerived_id] }
  b ≪≫ leftDerivedPrecompIso T G d

@[reassoc]
theorem leftDerivedTransportIso_hom_comp {X : C} (P : ProjectiveResolution X) :
    (leftDerivedTransportIso F T G a d).hom.app X ≫ ((T.mapProjectiveResolution P).isoLeftDerivedObj G d).hom =
      (P.isoLeftDerivedObj F d).hom ≫
        (HomologicalComplex.homologyFunctor E shape d).map
          ((Functor.mapHomologicalComplexCompIso a.symm shape).inv.app P.complex) := by
  let H := HomologicalComplex.homologyFunctor E shape d
  let e := P.isoLeftDerivedObj (T ⋙ G) d
  let k := ((T.mapProjectiveResolution P).isoLeftDerivedObj G d).hom
  let b := (Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ G)) shape).inv.app P.complex
  let c := (NatTrans.mapHomologicalComplex a.hom shape).app P.complex
  change ((NatTrans.leftDerived a.hom d).app X ≫ (leftDerivedPrecompIso T G d).hom.app X) ≫ k = _
  have hPre : (leftDerivedPrecompIso T G d).hom.app X ≫ k = e.hom ≫ H.map b := by
    change ((leftDerivedPrecompIso T G d).app X).hom ≫ k = _
    rw [leftDerivedPrecompIso_app_eq]
    exact leftDerivedPrecompIsoAt_hom_comp T G P d
  have hChain : c ≫ b = (Functor.mapHomologicalComplexCompIso a.symm shape).inv.app P.complex := by
    ext j
    change a.hom.app (P.complex.X j) ≫ 𝟙 _ = a.hom.app (P.complex.X j)
    exact Category.comp_id _
  rw [Category.assoc, hPre, ProjectiveResolution.leftDerived_app_eq a.hom P d]
  change (((P.isoLeftDerivedObj F d).hom ≫ H.map c ≫ e.inv) ≫ e.hom ≫ H.map b) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← H.map_comp, hChain]
  rfl

@[reassoc]
theorem leftDerivedTransportIso_inv_comp {X : C} (P : ProjectiveResolution X) :
    (leftDerivedTransportIso F T G a d).inv.app X ≫ (P.isoLeftDerivedObj F d).hom =
      ((T.mapProjectiveResolution P).isoLeftDerivedObj G d).hom ≫
        (HomologicalComplex.homologyFunctor E shape d).map
          ((Functor.mapHomologicalComplexCompIso a.symm shape).hom.app P.complex) := by
  let e := (leftDerivedTransportIso F T G a d).app X
  let k := (Functor.mapHomologicalComplexCompIso a.symm shape).app P.complex
  let H := HomologicalComplex.homologyFunctor E shape d
  have h := leftDerivedTransportIso_hom_comp F T G a d P
  change e.hom ≫ ((T.mapProjectiveResolution P).isoLeftDerivedObj G d).hom =
    (P.isoLeftDerivedObj F d).hom ≫ H.map k.inv at h
  change e.inv ≫ (P.isoLeftDerivedObj F d).hom = _ ≫ H.map k.hom
  rw [← cancel_mono (H.mapIso k).inv]
  change (e.inv ≫ (P.isoLeftDerivedObj F d).hom) ≫ H.map k.inv = (_ ≫ H.map k.hom) ≫ H.map k.inv
  rw [Category.assoc, ← h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← H.map_comp, Iso.hom_inv_id, H.map_id, Category.comp_id]

end QtSelection.Geometry.Character
