import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Restriction of a pushforward to an open subscheme

Restricting a pushforward to an open subscheme agrees with pushing
forward the restricted coefficient module along the restricted
morphism. The comparison is induced by the restriction unit on the
source and the restriction counit on the target.
-/

noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry Opposite

namespace QtSelection.Geometry.Cohomology

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)

set_option quotPrecheck false

local notation "V" => f ⁻¹ᵁ U
local notation "resX" => Scheme.Modules.restrictFunctor (V).ι
local notation "resY" => Scheme.Modules.restrictFunctor U.ι
local notation "incX" => Scheme.Modules.pushforward (V).ι
local notation "incY" => Scheme.Modules.pushforward U.ι
local notation "push" => Scheme.Modules.pushforward f
local notation "pushOpen" => Scheme.Modules.pushforward (f ∣_ U)

/-- Pushing forward along the two routes around an open pullback square
gives canonically isomorphic functors. -/
def pushforwardAcrossOpen : incX ⋙ push ≅ pushOpen ⋙ incY :=
  Scheme.Modules.pushforwardComp (V).ι f ≪≫
    Scheme.Modules.pushforwardCongr (morphismRestrict_ι f U).symm ≪≫
    (Scheme.Modules.pushforwardComp (f ∣_ U) U.ι).symm

/-- On sections, the comparison is restriction along the equality of the two preimages. -/
theorem pushforwardAcrossOpen_hom_app_app (N : (V).toScheme.Modules) (W : Y.Opens) :
    ((pushforwardAcrossOpen f U).hom.app N).app W =
      N.presheaf.map (eqToHom (congrArg (fun g ↦ g ⁻¹ᵁ W) (morphismRestrict_ι f U))).op := by
  simp only [pushforwardAcrossOpen, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforwardComp_inv_app_app, Scheme.Modules.pushforwardCongr_hom_app_app]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- On sections, the inverse comparison is restriction along the reversed equality. -/
theorem pushforwardAcrossOpen_inv_app_app (N : (V).toScheme.Modules) (W : Y.Opens) :
    ((pushforwardAcrossOpen f U).inv.app N).app W =
      N.presheaf.map (eqToHom (congrArg (fun g ↦ g ⁻¹ᵁ W) (morphismRestrict_ι f U).symm)).op := by
  simp only [pushforwardAcrossOpen, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforwardComp_inv_app_app, Scheme.Modules.pushforwardCongr_inv_app_app]
  exact (Category.comp_id _).trans (Category.id_comp _)

private def removeIntermediatePushforward :
    ((resX ⋙ incX) ⋙ push) ⋙ resY ≅ resX ⋙ pushOpen :=
  Functor.isoWhiskerRight
      (Functor.associator resX incX push ≪≫
        Functor.isoWhiskerLeft resX (pushforwardAcrossOpen f U)) resY ≪≫
    Functor.associator resX (pushOpen ⋙ incY) resY ≪≫
    Functor.isoWhiskerLeft resX
      (Functor.associator pushOpen incY resY ≪≫
        Functor.isoWhiskerLeft pushOpen (Scheme.Modules.restrictFunctorAdjCounitIso U.ι) ≪≫
        (Functor.rightUnitor pushOpen))

private def restrictionUnitOnOpen : push ⋙ resY ⟶ ((resX ⋙ incX) ⋙ push) ⋙ resY :=
  Functor.whiskerRight ((Functor.leftUnitor push).inv ≫
    Functor.whiskerRight (Scheme.Modules.restrictAdjunction (V).ι).unit push) resY

theorem restrictFunctor_map_app {A B : Scheme.{u}} (j : A ⟶ B) [IsOpenImmersion j]
    {M N : B.Modules} (g : M ⟶ N) (W : A.Opens) :
    ((Scheme.Modules.restrictFunctor j).map g).app W = g.app (j ''ᵁ W) := rfl

private theorem isIso_restrictionUnitOnOpen_app (M : X.Modules) :
    IsIso ((restrictionUnitOnOpen f U).app M) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro W
  let W' : X.Opens := f ⁻¹ᵁ (U.ι ''ᵁ W)
  have hle : W' ≤ (V).ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]
    exact f.preimage_mono (by
      intro y hy
      obtain ⟨z, _, rfl⟩ := hy
      exact z.property)
  have heq : (V).ι ''ᵁ ((V).ι ⁻¹ᵁ W') = W' := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hle]
  simp only [restrictionUnitOnOpen, Functor.whiskerRight_app, NatTrans.comp_app,
    Functor.leftUnitor_inv_app, Category.id_comp]
  rw [restrictFunctor_map_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.restrictAdjunction_unit_app_app]
  rw [show homOfLE ((V).ι.image_preimage_le W') = eqToHom heq from Subsingleton.elim _ _]
  exact (M.presheaf.mapIso ((eqToIso heq).op)).isIso_hom

/-- Direct image commutes with restriction to an open subscheme. -/
def pushforwardRestrictIso : push ⋙ resY ≅ resX ⋙ pushOpen := by
  have : IsIso (restrictionUnitOnOpen f U) :=
    (NatTrans.isIso_iff_isIso_app _).mpr (isIso_restrictionUnitOnOpen_app f U)
  exact asIso (restrictionUnitOnOpen f U) ≪≫ removeIntermediatePushforward f U

private theorem restrictFunctorAdjCounitIso_hom_app_app {A B : Scheme.{u}}
    (j : A ⟶ B) [IsOpenImmersion j] (M : A.Modules) (W : A.Opens) :
    ((Scheme.Modules.restrictFunctorAdjCounitIso j).hom.app M).app W =
      M.presheaf.map (eqToHom (j.preimage_image_eq W).symm).op :=
  Scheme.Modules.restrictAdjunction_counit_app_app j M W

set_option backward.isDefEq.respectTransparency false in
/-- On sections, the comparison is restriction along the equality
identifying the two preimages of the same open. -/
theorem pushforwardRestrictIso_hom_app_app (M : X.Modules) (W : U.toScheme.Opens) :
    ((pushforwardRestrictIso f U).hom.app M).app W =
      M.presheaf.map (eqToHom (image_morphismRestrict_preimage f U W)).op := by
  simp only [pushforwardRestrictIso, restrictionUnitOnOpen, removeIntermediatePushforward,
    asIso_hom, Iso.trans_hom, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.leftUnitor_inv_app, Functor.rightUnitor_hom_app,
    Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.comp_obj, Functor.id_obj, Category.id_comp, Category.comp_id]
  simp only [Scheme.Modules.Hom.comp_app, restrictFunctor_map_app,
    Scheme.Modules.pushforward_map_app, pushforwardAcrossOpen_hom_app_app,
    restrictFunctorAdjCounitIso_hom_app_app, Scheme.Modules.restrictAdjunction_unit_app_app]
  simp only [Scheme.Modules.pushforward_obj_presheaf_map, Scheme.Modules.restrict_map]
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun a ↦ M.presheaf.map a) (Subsingleton.elim _ _)

end QtSelection.Geometry.Cohomology
