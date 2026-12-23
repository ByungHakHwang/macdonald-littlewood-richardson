import QtSelection.Geometry.Canonical.SchemeModulePullbackUnitComposition

/-!
# Pullback of a section onto a chosen smaller open
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Scheme.{u}}

/-- The actual pullback section, restricted to an open contained in the
inverse image of the original open. -/
def schemeModulePullbackSectionOnLE (f : X ⟶ Y) (M : Y.Modules)
    {U : Y.Opens} {V : X.Opens} (hV : V ≤ f ⁻¹ᵁ U) (m : Γ(M, U)) :
    Γ((Scheme.Modules.pullback f).obj M, V) :=
  ((Scheme.Modules.pullback f).obj M).val.map (homOfLE hV).op
    (schemeModulePullbackSectionHom f M U m)

/-- Restricting the original section followed by pullback is the same
as directly pulling back the original section to the chosen open. -/
theorem schemeModulePullbackSectionOnLE_restrict (f : X ⟶ Y) (M : Y.Modules)
    {U U' : Y.Opens} {V : X.Opens} (hU : U' ≤ U) (hV : V ≤ f ⁻¹ᵁ U')
    (m : Γ(M, U)) :
    schemeModulePullbackSectionOnLE f M hV (M.val.map (homOfLE hU).op m) =
      schemeModulePullbackSectionOnLE f M (hV.trans (f.preimage_mono hU)) m := by
  let P := (Scheme.Modules.pullback f).obj M
  let e := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M
  let h := ((Opens.map f.base).map (homOfLE hU)).op
  have he := PresheafOfModules.naturality_apply e.val (homOfLE hU).op m
  change schemeModulePullbackSectionHom f M U' (M.val.map (homOfLE hU).op m) =
    P.val.map h (schemeModulePullbackSectionHom f M U m) at he
  unfold schemeModulePullbackSectionOnLE
  rw [he, ← P.val.map_comp_apply]
  exact P.val.congr_map_apply (Subsingleton.elim _ _) _

/-- The pullback-composition isomorphism carries simultaneous pullback to
successive pullback, including when the final open is smaller. -/
theorem schemeModulePullbackComp_inv_app_sectionOnLE (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) {U : Z.Opens} {W : X.Opens} (hW : W ≤ (f ≫ g) ⁻¹ᵁ U)
    (m : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).app W
      (schemeModulePullbackSectionOnLE (f ≫ g) M hW m) =
    schemeModulePullbackSectionOnLE f ((Scheme.Modules.pullback g).obj M) hW
      (schemeModulePullbackSectionHom g M U m) := by
  let e := (Scheme.Modules.pullbackComp f g).inv.app M
  let r := (homOfLE hW).op
  let x := schemeModulePullbackSectionHom (f ≫ g) M U m
  exact (PresheafOfModules.naturality_apply e.val r x).trans
    (congrArg (fun y ↦ ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M)).val.map r y)
      (schemeModulePullbackComp_inv_app_unit f g M U m))

/-- The pullback comparison for equal maps preserves a section pulled
back to any common smaller open. -/
theorem schemeModulePullbackCongr_hom_app_sectionOnLE {f g : X ⟶ Y} (e : f = g)
    (M : Y.Modules) {U : Y.Opens} {V : X.Opens} (hV : V ≤ f ⁻¹ᵁ U)
    (hV' : V ≤ g ⁻¹ᵁ U) (m : Γ(M, U)) :
    ((Scheme.Modules.pullbackCongr e).hom.app M).app V
      (schemeModulePullbackSectionOnLE f M hV m) =
    schemeModulePullbackSectionOnLE g M hV' m := by
  subst g
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_refl, NatTrans.id_app,
    Scheme.Modules.Hom.id_app]
  rfl

/-- Comparing pullback with restriction by an open immersion carries
the pulled-back section to the original one. -/
theorem schemeModuleRestrictFunctorIsoPullback_inv_app_sectionOnLE (j : X ⟶ Y)
    [IsOpenImmersion j] (M : Y.Modules) (V : X.Opens) (m : Γ(M, j ''ᵁ V)) :
    ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M).app V
      (schemeModulePullbackSectionOnLE j M (j.preimage_image_eq V).ge m) = m := by
  have h : (homOfLE (j.preimage_image_eq V).ge).op =
      (eqToHom (j.preimage_image_eq V).symm).op := Subsingleton.elim _ _
  rw [schemeModulePullbackSectionOnLE, h]
  exact schemeModuleRestrictFunctorIsoPullback_inv_app_unit j M V m

end QtSelection.Geometry.Canonical
