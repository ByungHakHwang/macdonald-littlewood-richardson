import QtSelection.Geometry.Canonical.SchemeModulePullbackSectionRestriction
import QtSelection.Geometry.Canonical.SchemeModuleTensorPullbackNaturality

/-!
# The composite pullback comparison on an open square
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option hygiene false
local notation "L" => Scheme.Modules.pullback f
local notation "L'" => Scheme.Modules.pullback g
set_option hygiene true

variable {X Y X' Y' : Scheme.{u}} (f : Y ⟶ X) (g : Y' ⟶ X')
  (i : X' ⟶ X) (j : Y' ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
  (h : j ≫ f = g ≫ i)

/-- The comparison obtained by composing the actual restriction and
pullback isomorphisms around a commutative square. -/
def schemeModulePullbackOpenSquareCompositeIso (M : X.Modules) :
    ((L).obj M).restrict j ≅ (L').obj (M.restrict i) :=
  (Scheme.Modules.restrictFunctorIsoPullback j).app ((L).obj M) ≪≫
    (Scheme.Modules.pullbackComp j f).app M ≪≫ (Scheme.Modules.pullbackCongr h).app M ≪≫
    (Scheme.Modules.pullbackComp g i).symm.app M ≪≫
    (L').mapIso ((Scheme.Modules.restrictFunctorIsoPullback i).symm.app M)

private theorem pullbackSectionOnLE_naturality {A B : Scheme.{u}} (q : A ⟶ B)
    {M N : B.Modules} (a : M ⟶ N) {U : B.Opens} {V : A.Opens}
    (hV : V ≤ q ⁻¹ᵁ U) (x : Γ(M, U)) :
    ((Scheme.Modules.pullback q).map a).app V (schemeModulePullbackSectionOnLE q M hV x) =
      schemeModulePullbackSectionOnLE q N hV (a.app U x) := by
  let b := (Scheme.Modules.pullback q).map a
  let r := (homOfLE hV).op
  exact (PresheafOfModules.naturality_apply b.val r (schemeModulePullbackSectionHom q M U x)).trans
    (congrArg (((Scheme.Modules.pullback q).obj N).val.map r)
      (schemeModulePullbackSectionHom_naturality q a U x))

/-- The composite transports the actual pullback unit after restricting
to the image of the source chart, even for a smaller source chart. -/
theorem schemeModulePullbackOpenSquareCompositeIso_hom_top_unit (M : X.Modules)
    (hU : j ''ᵁ (⊤ : Y'.Opens) ≤ f ⁻¹ᵁ (i ''ᵁ (⊤ : X'.Opens)))
    (m : Γ(M, i ''ᵁ (⊤ : X'.Opens))) :
    (schemeModulePullbackOpenSquareCompositeIso f g i j h M).hom.app ⊤
      (schemeModulePullbackSectionOnLE f M hU m) =
    schemeModulePullbackSectionHom g (M.restrict i) ⊤ m := by
  let U := i ''ᵁ (⊤ : X'.Opens)
  let V := j ''ᵁ (⊤ : Y'.Opens)
  let A := (L).obj M
  let B := (Scheme.Modules.pullback i).obj M
  let a := (Scheme.Modules.restrictFunctorIsoPullback j).app A
  let b := (Scheme.Modules.pullbackComp j f).app M
  let c := (Scheme.Modules.pullbackCongr h).app M
  let d := (Scheme.Modules.pullbackComp g i).app M
  let e := (Scheme.Modules.restrictFunctorIsoPullback i).app M
  let α : (⊤ : Y'.Opens) ≤ j ⁻¹ᵁ V := (j.preimage_image_eq ⊤).ge
  let β : (⊤ : Y'.Opens) ≤ (j ≫ f) ⁻¹ᵁ U := α.trans (j.preimage_mono hU)
  let γ : (⊤ : Y'.Opens) ≤ g ⁻¹ᵁ (⊤ : X'.Opens) := le_rfl
  let δ : (⊤ : X'.Opens) ≤ i ⁻¹ᵁ U := (i.preimage_image_eq ⊤).ge
  let ε : (⊤ : Y'.Opens) ≤ (g ≫ i) ⁻¹ᵁ U := γ.trans (g.preimage_mono δ)
  let x := schemeModulePullbackSectionOnLE f M hU m
  let y := schemeModulePullbackSectionOnLE j A α x
  have ha : a.inv.app ⊤ y = x :=
    schemeModuleRestrictFunctorIsoPullback_inv_app_sectionOnLE j A ⊤ x
  have ha' : a.hom.app ⊤ x = y := by
    exact (congrArg (a.hom.app ⊤) ha).symm.trans (congr($(a.inv_hom_id).val.app (op ⊤) y))
  have hb : b.hom.app ⊤ y = schemeModulePullbackSectionOnLE (j ≫ f) M β m := by
    let t := schemeModulePullbackSectionOnLE (j ≫ f) M β m
    have hbt : b.inv.app ⊤ t = y :=
      (schemeModulePullbackComp_inv_app_sectionOnLE j f M β m).trans
        (schemeModulePullbackSectionOnLE_restrict j A hU α
          (schemeModulePullbackSectionHom f M U m)).symm
    exact (congrArg (b.hom.app ⊤) hbt).symm.trans (congr($(b.inv_hom_id).val.app (op ⊤) t))
  have hc : c.hom.app ⊤ (schemeModulePullbackSectionOnLE (j ≫ f) M β m) =
      schemeModulePullbackSectionOnLE (g ≫ i) M ε m :=
    schemeModulePullbackCongr_hom_app_sectionOnLE h M β ε m
  have hd : d.inv.app ⊤ (schemeModulePullbackSectionOnLE (g ≫ i) M ε m) =
      schemeModulePullbackSectionOnLE g B γ (schemeModulePullbackSectionOnLE i M δ m) :=
    (schemeModulePullbackComp_inv_app_sectionOnLE g i M ε m).trans
      (schemeModulePullbackSectionOnLE_restrict g B δ γ
        (schemeModulePullbackSectionHom i M U m)).symm
  have he : e.inv.app ⊤ (schemeModulePullbackSectionOnLE i M δ m) = m :=
    schemeModuleRestrictFunctorIsoPullback_inv_app_sectionOnLE i M ⊤ m
  change ((L').map e.inv).app ⊤ (d.inv.app ⊤ (c.hom.app ⊤ (b.hom.app ⊤ (a.hom.app ⊤ x)))) = _
  rw [ha', hb, hc, hd, pullbackSectionOnLE_naturality, he]
  change ((L').obj (M.restrict i)).val.map (𝟙 _) _ = _
  rw [PresheafOfModules.map_id]
  rfl

end QtSelection.Geometry.Canonical
