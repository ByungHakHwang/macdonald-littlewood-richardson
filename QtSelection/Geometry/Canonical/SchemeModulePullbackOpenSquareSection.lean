import QtSelection.Geometry.Canonical.SchemeModulePullbackOpenSquare
import QtSelection.Geometry.Canonical.SchemeModuleTensorPullback

/-!
# Evaluation of the pullback unit in an open square
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

section OpenImmersion

variable {X X' : Scheme.{u}} (i : X' ⟶ X) [IsOpenImmersion i]

/-- View a section over the image of an open immersion as a section on
the whole open subscheme. -/
def schemeModuleRestrictionTopSection (M : X.Modules) {U : X.Opens}
    (hU : i ''ᵁ (⊤ : X'.Opens) = U) (m : Γ(M, U)) : Γ(M.restrict i, ⊤) :=
  M.val.map (eqToHom hU).op m

private theorem schemeModuleRestrictionTopSection_eq_unit (M : X.Modules) {U : X.Opens}
    (hU : i ''ᵁ (⊤ : X'.Opens) = U) (m : Γ(M, U))
    (k : op (i ⁻¹ᵁ U) ⟶ op (⊤ : X'.Opens)) :
    (M.restrict i).val.map k (((Scheme.Modules.restrictAdjunction i).unit.app M).app U m) =
      schemeModuleRestrictionTopSection i M hU m := by
  rw [Scheme.Modules.restrictAdjunction_unit_app_app]
  change M.val.map (i.opensFunctor.map k.unop).op
    (M.val.map (homOfLE (i.image_preimage_le U)).op m) = M.val.map (eqToHom hU).op m
  rw [← PresheafOfModules.map_comp_apply]
  exact M.val.congr_map_apply (Subsingleton.elim _ _) m

end OpenImmersion

section OpenSquare

variable {X Y X' Y' : Scheme.{u}} (f : Y ⟶ X) (g : Y' ⟶ X')
  (i : X' ⟶ X) (j : Y' ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
  (h : j ≫ f = g ≫ i)

local notation "L" => Scheme.Modules.pullback f
local notation "L'" => Scheme.Modules.pullback g
local notation "P" => Scheme.Modules.pushforward j ⋙ Scheme.Modules.pushforward f
local notation "A'" => Scheme.Modules.pullbackPushforwardAdjunction g
local notation "square" => schemeModulePullbackOpenSquareIso f g i j h

/-- After transporting sections to the two open subschemes, the global
pullback unit and the unit of the restricted morphism agree. -/
theorem schemeModulePullbackOpenSquareIso_hom_top_unit (M : X.Modules)
    (U : X.Opens) (hU : i ''ᵁ (⊤ : X'.Opens) = U) (hV : j ''ᵁ (⊤ : Y'.Opens) = f ⁻¹ᵁ U)
    (m : Γ(M, U)) :
    ((square).hom.app M).app ⊤
      (schemeModuleRestrictionTopSection j ((L).obj M) hV (schemeModulePullbackSectionHom f M U m)) =
    schemeModulePullbackSectionHom g (M.restrict i) ⊤ (schemeModuleRestrictionTopSection i M hU m) := by
  let B := (L).obj M
  let F := B.restrict j
  let G := (L').obj (M.restrict i)
  let e : F ⟶ G := (square).hom.app M
  let V := f ⁻¹ᵁ U
  let W := i ⁻¹ᵁ U
  let Z := j ⁻¹ᵁ V
  let u := schemeModulePullbackSectionHom f M U m
  let t := ((Scheme.Modules.restrictAdjunction j).unit.app B).app V u
  let s := ((Scheme.Modules.restrictAdjunction i).unit.app M).app U m
  have hW : W = ⊤ := (congrArg (fun O : X.Opens ↦ i ⁻¹ᵁ O) hU.symm).trans (i.preimage_image_eq ⊤)
  have hZ : Z = ⊤ := (congrArg (fun O : Y.Opens ↦ j ⁻¹ᵁ O) hV.symm).trans (j.preimage_image_eq ⊤)
  have hc : Z = g ⁻¹ᵁ W := congrArg (fun p : Y' ⟶ X ↦ p ⁻¹ᵁ U) h
  let α : op (g ⁻¹ᵁ W) ⟶ op Z := (eqToHom hc).op
  let β : op Z ⟶ op (⊤ : Y'.Opens) := (eqToHom hZ.symm).op
  let γ : op W ⟶ op (⊤ : X'.Opens) := (eqToHom hW.symm).op
  let δ := (Opens.map g.base).op.map γ
  have hm := congrArg (fun a : M ⟶ (P).obj G ↦ a.app U m)
    (schemeModulePullbackOpenSquareIso_unit f g i j h M)
  have hm' : e.app Z t = G.val.map α (schemeModulePullbackSectionHom g (M.restrict i) W s) := by
    simp only [Adjunction.comp_unit_app, Functor.comp_map, Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply,
      Scheme.Modules.pushforward_map_app, schemeModulePushforwardOpenSquareIso, Iso.trans_inv,
      NatTrans.comp_app, Iso.symm_inv, Scheme.Modules.pushforwardComp_inv_app_app,
      Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_inv_app_app,
      Category.comp_id] at hm
    exact hm
  have hδ : α ≫ β = δ := Subsingleton.elim _ _
  have ht : F.val.map β t = schemeModuleRestrictionTopSection j B hV u :=
    schemeModuleRestrictionTopSection_eq_unit j B hV u β
  have hs : (M.restrict i).val.map γ s = schemeModuleRestrictionTopSection i M hU m :=
    schemeModuleRestrictionTopSection_eq_unit i M hU m γ
  calc
    _ = e.app ⊤ (F.val.map β t) := congrArg (e.app ⊤) ht.symm
    _ = G.val.map β (e.app Z t) := (PresheafOfModules.naturality_apply e.val β t)
    _ = G.val.map β (G.val.map α (schemeModulePullbackSectionHom g (M.restrict i) W s)) :=
      congrArg (G.val.map β ·) hm'
    _ = G.val.map δ (schemeModulePullbackSectionHom g (M.restrict i) W s) := by
      let z := schemeModulePullbackSectionHom g (M.restrict i) W s
      exact (G.val.map_comp_apply α β z).symm.trans (G.val.congr_map_apply hδ z)
    _ = schemeModulePullbackSectionHom g (M.restrict i) ⊤ ((M.restrict i).val.map γ s) :=
      (PresheafOfModules.naturality_apply ((A').unit.app (M.restrict i)).val γ s).symm
    _ = _ := congrArg (schemeModulePullbackSectionHom g (M.restrict i) ⊤) hs

end OpenSquare

end QtSelection.Geometry.Canonical
