import QtSelection.Geometry.Character.PointTorCoefficientAction

/-!
# Equivariant flat base change for point Tor
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Koszul

open Character

universe u

set_option backward.isDefEq.respectTransparency false

variable {R S A : Type u} [CommRing R] [CommRing S] [CommRing A]
variable (f : R →+* S) (g : S →+* A) (hf : f.Flat)
variable (α : R ≃+* R) (β : S ≃+* S)
variable (h : ∀ r, f (α r) = β (f r))
variable (hR : ∀ r, (g.comp f) (α r) = (g.comp f) r) (hS : ∀ s, g (β s) = g s)

private abbrev semilinearExtend {B C : Type u} [CommRing B] [CommRing C] (k : B →+* C) :
    ModuleCat.{u} B ⥤ ModuleCat.{u} C := ModuleCat.extendScalars k

private abbrev semilinearRestrict {B C : Type u} [CommRing B] [CommRing C] (k : B →+* C) :
    ModuleCat.{u} C ⥤ ModuleCat.{u} B := ModuleCat.restrictScalars k

local notation "shape" => ComplexShape.down ℕ
local notation "Ext" => semilinearExtend f
local notation "F₁" => semilinearExtend (g.comp f)
local notation "F₂" => semilinearExtend g
local notation "T₁" => semilinearRestrict α.toRingHom
local notation "T₂" => semilinearRestrict β.toRingHom

attribute [local instance] Koszul.extendScalarsAdditive

set_option maxHeartbeats 1800000 in
/-- The flat base change isomorphism intertwines semilinear maps over
compatible automorphisms fixing the point. -/
@[reassoc]
theorem pointTorOver_flatBaseChange_semilinear {M : ModuleCat.{u} R}
    (v : M ⟶ (T₁).obj M) (d : ℕ) :
    pointTorOverSemilinearAction (g.comp f) α hR v d ≫ (pointTorOver_flatBaseChange f g hf d).hom.app M =
      (pointTorOver_flatBaseChange f g hf d).hom.app M ≫
        pointTorOverSemilinearAction g β hS (extendScalarsSemilinear f α β h v) d := by
  let P := projectiveResolution M
  let Q := (T₁).mapProjectiveResolution P
  let φ : P.complex ⟶ ((T₁).mapHomologicalComplex shape).obj P.complex :=
    ProjectiveResolution.lift v P Q
  let P' := pointTorFlatBaseChangeResolution f hf P
  let U := (Ext).mapHomologicalComplex shape
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} A) shape d
  let η := extendScalarsTwistIso f α β h
  let ηc := (Functor.mapHomologicalComplexCompIso (Iso.refl (T₁ ⋙ Ext)) shape) ≪≫
    NatIso.mapHomologicalComplex η shape ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl (Ext ⋙ T₂)) shape).symm
  let ψ : P'.complex ⟶ ((T₂).mapHomologicalComplex shape).obj P'.complex :=
    U.map φ ≫ ηc.hom.app P.complex
  have hφ : φ.f 0 ≫ (T₁).map (P.π.f 0) = P.π.f 0 ≫ v := by
    have hLift := ProjectiveResolution.lift_commutes_zero v P Q
    rw [show Q.π.f 0 = (T₁).map (P.π.f 0) from mapProjectiveResolution_π_f_zero T₁ P] at hLift
    exact hLift
  have hψf (j : ℕ) : ψ.f j =
      (Ext).map (φ.f j) ≫ η.hom.app (P.complex.X j) := by
    change (Ext).map (φ.f j) ≫ (𝟙 _ ≫ η.hom.app (P.complex.X j) ≫ 𝟙 _) = _
    simp
  have hψ : ψ.f 0 ≫ (T₂).map (P'.π.f 0) = P'.π.f 0 ≫ extendScalarsSemilinear f α β h v := by
    rw [hψf, show P'.π.f 0 = _ from pointTorFlatBaseChangeResolution_π_f_zero f hf P]
    change ((Ext).map (φ.f 0) ≫ η.hom.app (P.complex.X 0)) ≫ (T₂).map ((Ext).map (P.π.f 0)) =
      (Ext).map (P.π.f 0) ≫ ((Ext).map v ≫ η.hom.app M)
    have hNat : η.hom.app (P.complex.X 0) ≫ (T₂).map ((Ext).map (P.π.f 0)) =
        (Ext).map ((T₁).map (P.π.f 0)) ≫ η.hom.app M := (η.hom.naturality (P.π.f 0)).symm
    have hLift : (Ext).map (φ.f 0) ≫ (Ext).map ((T₁).map (P.π.f 0)) =
        (Ext).map (P.π.f 0) ≫ (Ext).map v := by
      rw [← (Ext).map_comp, ← (Ext).map_comp]
      exact congrArg (Ext).map hφ
    rw [Category.assoc, hNat, ← Category.assoc, hLift, Category.assoc]
  let act₁ := pointTorOverSemilinearAction (g.comp f) α hR v d
  let act₂ := pointTorOverSemilinearAction g β hS (extendScalarsSemilinear f α β h v) d
  let c₁ := pointCoefficientTensorAction (g.comp f) α hR P φ
  let c₂ := pointCoefficientTensorAction g β hS P' ψ
  let cmp := (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp f g).symm shape).inv.app
    P.complex
  let e₁ := (P.isoLeftDerivedObj F₁ d).hom
  let e₂ := (P'.isoLeftDerivedObj F₂ d).hom
  let e := (pointTorOver_flatBaseChange f g hf d).hom.app M
  have hChain : c₁ ≫ cmp = cmp ≫ c₂ := by
    apply HomologicalComplex.hom_ext
    intro j
    simp only [HomologicalComplex.comp_f]
    change ((F₁).map (φ.f j) ≫ (pointCoefficientTwistIso (g.comp f) α hR).hom.app (P.complex.X j)) ≫
        (ModuleCat.extendScalarsComp f g).hom.app (P.complex.X j) =
      (ModuleCat.extendScalarsComp f g).hom.app (P.complex.X j) ≫ (F₂).map (ψ.f j) ≫
        (pointCoefficientTwistIso g β hS).hom.app ((Ext).obj (P.complex.X j))
    rw [hψf, Category.assoc]
    exact pointTensorBaseChange_semilinear f α β h g hS hR (φ.f j)
  have hHomology : H.map c₁ ≫ H.map cmp = H.map cmp ≫ H.map c₂ := by
    rw [← H.map_comp, ← H.map_comp, hChain]
  have hAct₁ : act₁ ≫ e₁ = e₁ ≫ H.map c₁ :=
    pointTorOverSemilinearAction_isoLeftDerivedObj (g.comp f) α hR P v φ hφ d
  have hAct₂ : act₂ ≫ e₂ = e₂ ≫ H.map c₂ :=
    pointTorOverSemilinearAction_isoLeftDerivedObj g β hS P' (extendScalarsSemilinear f α β h v) ψ hψ d
  have hCmp : e ≫ e₂ = e₁ ≫ H.map cmp := pointTorOver_flatBaseChange_hom_comp f g hf P d
  have : Mono e₂ := inferInstanceAs (Mono (P'.isoLeftDerivedObj F₂ d).hom)
  change act₁ ≫ e = e ≫ act₂
  apply (cancel_mono e₂).mp
  calc
    (act₁ ≫ e) ≫ e₂ = (act₁ ≫ e₁) ≫ H.map cmp := by rw [Category.assoc, hCmp, Category.assoc]
    _ = e₁ ≫ (H.map c₁ ≫ H.map cmp) := by rw [hAct₁, Category.assoc]
    _ = (e ≫ e₂) ≫ H.map c₂ := by rw [hHomology, hCmp, Category.assoc]
    _ = (e ≫ act₂) ≫ e₂ := by simp only [Category.assoc, hAct₂]

end QtSelection.Geometry.Koszul
