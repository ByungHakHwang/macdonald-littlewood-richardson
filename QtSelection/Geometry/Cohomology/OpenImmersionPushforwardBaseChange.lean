import QtSelection.Geometry.Cohomology.OpenPushforwardBaseChange

/-!
# Direct image and restriction to an open-immersion square
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Cohomology

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option hygiene false
local notation "resX" => Scheme.Modules.restrictFunctor c
local notation "resY" => Scheme.Modules.restrictFunctor j
local notation "incX" => Scheme.Modules.pushforward c
local notation "incY" => Scheme.Modules.pushforward j
local notation "push" => Scheme.Modules.pushforward a
local notation "push'" => Scheme.Modules.pushforward b
set_option hygiene true

variable {X Y X' Y' : Scheme.{u}} (a : Y ⟶ X) (b : Y' ⟶ X')
  (j : X' ⟶ X) (c : Y' ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion c]

private def openSquarePushforwardUnit : push ⋙ resY ⟶ ((resX ⋙ incX) ⋙ push) ⋙ resY :=
  Functor.whiskerRight ((Functor.leftUnitor push).inv ≫
    Functor.whiskerRight (Scheme.Modules.restrictAdjunction c).unit push) resY

private theorem isIso_openSquarePushforwardUnit
    (hrange : c.opensRange = a ⁻¹ᵁ j.opensRange) (M : Y.Modules) :
    IsIso ((openSquarePushforwardUnit a j c).app M) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro W
  let W' : Y.Opens := a ⁻¹ᵁ (j ''ᵁ W)
  have hle : W' ≤ c.opensRange := by
    rw [hrange]
    exact a.preimage_mono (by
      intro y hy
      obtain ⟨z, _, rfl⟩ := hy
      exact ⟨z, rfl⟩)
  have heq : c ''ᵁ (c ⁻¹ᵁ W') = W' := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hle]
  change IsIso (((Scheme.Modules.restrictAdjunction c).unit.app M).app W')
  rw [Scheme.Modules.restrictAdjunction_unit_app_app]
  rw [show homOfLE (c.image_preimage_le W') = eqToHom heq from Subsingleton.elim _ _]
  exact (M.presheaf.mapIso ((eqToIso heq).op)).isIso_hom

/-- Restriction commutes with direct image in an open square whenever the
upper immersion is the full preimage of the lower immersion. -/
def pushforwardRestrictIsoOfOpenSquare (hcomm : c ≫ a = b ≫ j)
    (hrange : c.opensRange = a ⁻¹ᵁ j.opensRange) :
    push ⋙ resY ≅ resX ⋙ push' := by
  let e : incX ⋙ push ≅ push' ⋙ incY := Scheme.Modules.pushforwardComp c a ≪≫
    Scheme.Modules.pushforwardCongr hcomm ≪≫ (Scheme.Modules.pushforwardComp b j).symm
  let unit := openSquarePushforwardUnit a j c
  let : IsIso unit := (NatTrans.isIso_iff_isIso_app _).mpr (isIso_openSquarePushforwardUnit a j c hrange)
  exact asIso unit ≪≫
    Functor.isoWhiskerRight
      (Functor.associator resX incX push ≪≫ Functor.isoWhiskerLeft resX e) resY ≪≫
    Functor.associator resX (push' ⋙ incY) resY ≪≫
    Functor.isoWhiskerLeft resX
      (Functor.associator push' incY resY ≪≫
        Functor.isoWhiskerLeft push' (Scheme.Modules.restrictFunctorAdjCounitIso j) ≪≫
        Functor.rightUnitor push')

/-- The two open sets used to evaluate the pushforwards in an open
base-change square are the same open of the original source. -/
theorem openSquare_image_preimage_eq (hcomm : c ≫ a = b ≫ j)
    (hrange : c.opensRange = a ⁻¹ᵁ j.opensRange) (W : X'.Opens) :
    c ''ᵁ (b ⁻¹ᵁ W) = a ⁻¹ᵁ (j ''ᵁ W) := by
  let U : Y.Opens := a ⁻¹ᵁ (j ''ᵁ W)
  have hPre : c ⁻¹ᵁ U = b ⁻¹ᵁ W := by
    change c ⁻¹ᵁ (a ⁻¹ᵁ (j ''ᵁ W)) = _
    rw [← Scheme.Hom.comp_preimage, hcomm, Scheme.Hom.comp_preimage, j.preimage_image_eq]
  have hLe : U ≤ c.opensRange := by
    rw [hrange]
    exact a.preimage_mono fun _ ⟨x, _, h⟩ ↦ ⟨x, h⟩
  rw [← hPre, Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hLe]

/-- On sections, the direct-image comparison is the identification of
the two descriptions of the same preimage open. -/
theorem pushforwardRestrictIsoOfOpenSquare_hom_app_app (hcomm : c ≫ a = b ≫ j)
    (hrange : c.opensRange = a ⁻¹ᵁ j.opensRange) (M : Y.Modules) (W : X'.Opens)
    (z : Γ(M, a ⁻¹ᵁ (j ''ᵁ W))) :
    (((pushforwardRestrictIsoOfOpenSquare a b j c hcomm hrange).hom.app M).app W) z =
      M.presheaf.map (eqToHom (openSquare_image_preimage_eq a b j c hcomm hrange W)).op z := by
  unfold pushforwardRestrictIsoOfOpenSquare openSquarePushforwardUnit
  simp only [Iso.trans_hom, asIso_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.leftUnitor_inv_app, Functor.rightUnitor_hom_app,
    Functor.map_comp, Category.id_comp]
  let u := (Scheme.Modules.restrictAdjunction c).unit.app M
  let e := (Scheme.Modules.pushforwardCongr hcomm).hom.app (M.restrict c)
  let d := (Scheme.Modules.restrictAdjunction j).counit.app ((push').obj (M.restrict c))
  change (d.app W) (e.app (j ''ᵁ W) (u.app (a ⁻¹ᵁ (j ''ᵁ W)) z)) = _
  rw [Scheme.Modules.restrictAdjunction_unit_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
    Scheme.Modules.restrictAdjunction_counit_app_app]
  change (M.presheaf.map _ (M.presheaf.map _ (M.presheaf.map _ z))) = _
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp,
    ← M.presheaf.map_comp]
  congr 1

end QtSelection.Geometry.Cohomology
