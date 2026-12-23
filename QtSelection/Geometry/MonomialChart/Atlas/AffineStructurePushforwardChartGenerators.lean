import QtSelection.Geometry.Canonical.AffineDualPushforward
import QtSelection.Geometry.Cohomology.OpenImmersionPushforwardBaseChange
import QtSelection.Geometry.MonomialChart.Atlas.AffineChartRegularGenerator
import QtSelection.Geometry.MonomialChart.Atlas.UniversalFamilyAffineRestriction

/-!
# Native functions on the affine chart of a structure direct image
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Cohomology

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "b" => Spec.algebraMap R A
local notation "Q" => SheafOfModules.unit Y.ringCatSheaf
set_option hygiene true

variable {X Y : Scheme.{u}} (p : Y ⟶ X)
  {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
  (c : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion c]
  (h : c ≫ p = Spec.algebraMap R A ≫ j)
  (hr : c.opensRange = p ⁻¹ᵁ j.opensRange)

/-- The restriction of the actual structure direct image is the associated
module of the affine algebra of its inverse image chart. -/
def affineStructurePushforwardChartIso :
    ((Scheme.Modules.pushforward p).obj (Q)).restrict j ≅ tilde (ModuleCat.of R A) :=
  (pushforwardRestrictIsoOfOpenSquare p (b) j c h hr).app (Q) ≪≫
    (Scheme.Modules.pushforward (b)).mapIso (Scheme.Modules.restrictUnitIso c) ≪≫
    affinePushforwardUnitIsoTilde R A

/-- The inverse sends an affine algebra generator to the restriction of
its actual regular function on the image of the ordered affine chart. -/
theorem affineStructurePushforwardChartIso_inv_toOpen_restriction
    (U : (Spec (CommRingCat.of R)).Opens) (x : A) :
    (affineStructurePushforwardChartIso p j c h hr).inv.val.app (op U)
      (tilde.toOpen (ModuleCat.of R A) U x) =
    Y.presheaf.map (homOfLE (show p ⁻¹ᵁ (j ''ᵁ U) ≤ c.opensRange from
      hr.symm ▸ p.preimage_mono (j.image_le_opensRange U))).op
        ((affineSpecOpenCoordinateIso c).inv x) := by
  let V := (b) ⁻¹ᵁ U
  let W := p ⁻¹ᵁ (j ''ᵁ U)
  let e := (pushforwardRestrictIsoOfOpenSquare p (b) j c h hr).app (Q)
  let h₀ := openSquare_image_preimage_eq p (b) j c h hr U
  let f := (eqToHom h₀).op
  let g := (eqToHom h₀.symm).op
  let y := ((c).appIso V).inv (tilde.toOpen (ModuleCat.of A A) V x)
  let z := Y.presheaf.map g y
  have he := pushforwardRestrictIsoOfOpenSquare_hom_app_app p (b) j c h hr (Q) U z
  change e.hom.val.app (op U) z = Y.presheaf.map f z at he
  have hc : g ≫ f = 𝟙 _ := Subsingleton.elim _ _
  have ht : e.hom.val.app (op U) z = y := by
    rw [he]
    change Y.presheaf.map f (Y.presheaf.map g y) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hc]
    exact congr($(Y.presheaf.map_id (op (c ''ᵁ V))) y)
  have hw : (affineStructurePushforwardChartIso p j c h hr).inv.val.app (op U)
      (tilde.toOpen (ModuleCat.of R A) U x) = e.inv.val.app (op U) y := by
    change e.inv.val.app (op U) ((c.appIso V).inv
      ((affinePushforwardUnitIsoTilde R A).inv.val.app (op U)
        (tilde.toOpen (ModuleCat.of R A) U x))) = _
    rw [affinePushforwardUnitIsoTilde_inv_toOpen]
  let θ := (affineSpecOpenCoordinateIso c).inv x
  let k := (homOfLE (c.image_le_opensRange V)).op
  let k' := (homOfLE (show W ≤ c.opensRange from hr.symm ▸
    p.preimage_mono (j.image_le_opensRange U))).op
  have hy : y = Y.presheaf.map k θ :=
    affineSpecOpenCoordinateIso_inv_restrict_regularGenerator c V x
  have hz : z = Y.presheaf.map k' θ := by
    change Y.presheaf.map g y = _
    rw [hy, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact congrArg (fun q ↦ Y.presheaf.map q θ) (Subsingleton.elim _ _)
  exact hw.trans ((congrArg (e.inv.val.app (op U)) ht).symm.trans
    ((congr($(e.hom_inv_id).val.app (op U) z)).trans hz))

/-- Expressing a restricted native function in a smaller affine source
chart changes exactly its algebra coefficients. -/
theorem affineStructurePushforwardChartIso_inv_toOpen_affine_refinement
    (U : (Spec (CommRingCat.of R)).Opens) (x : A)
    {C : Type u} [CommRing C] (d : Spec (CommRingCat.of C) ⟶ Y) [IsOpenImmersion d]
    (v : CommRingCat.of A ⟶ CommRingCat.of C) (hd : d = Spec.map v ≫ c)
    (hU : d.opensRange = p ⁻¹ᵁ (j ''ᵁ U)) :
    (affineSpecOpenCoordinateIso d).hom (Y.presheaf.map (eqToHom hU).op
      ((affineStructurePushforwardChartIso p j c h hr).inv.val.app (op U)
        (tilde.toOpen (ModuleCat.of R A) U x))) = v x := by
  let W := p ⁻¹ᵁ (j ''ᵁ U)
  let s := (homOfLE (show W ≤ c.opensRange from hr.symm ▸
    p.preimage_mono (j.image_le_opensRange U))).op
  let t := (eqToHom hU).op
  let r := (homOfLE (affineSpecOpen_le_of_factor c d v hd)).op
  have hst : s ≫ t = r := Subsingleton.elim _ _
  have hS := affineStructurePushforwardChartIso_inv_toOpen_restriction p j c h hr U x
  let x₀ := (affineSpecOpenCoordinateIso c).inv x
  have hF := affineSpecOpenCoordinateIso_restrict c d v hd
  rw [hS]
  change (affineSpecOpenCoordinateIso d).hom (Y.presheaf.map t (Y.presheaf.map s x₀)) = _
  have hc : Y.presheaf.map s ≫ Y.presheaf.map t = Y.presheaf.map r := by
    rw [← Functor.map_comp, hst]
  have hm : Y.presheaf.map s ≫ Y.presheaf.map t ≫ (affineSpecOpenCoordinateIso d).hom =
      (affineSpecOpenCoordinateIso c).hom ≫ v := by
    rw [← Category.assoc, hc, hF]
  have he := congrArg (fun l : Γ(Y, c.opensRange) ⟶ CommRingCat.of C ↦ l x₀) hm
  exact he.trans (congrArg v ((affineSpecOpenCoordinateIso c).inv_hom_id_apply x))

end QtSelection.Geometry.MonomialChart.Atlas
