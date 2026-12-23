import QtSelection.Geometry.Canonical.OpenRestrictionSheafificationEvaluation
import QtSelection.Geometry.Canonical.TildeExteriorPower

/-!
# Exterior powers and restriction of scheme modules
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

section Restrict

set_option hygiene false
local notation "P" => exteriorPresheaf (M.restrict j).val n
local notation "Q" => exteriorPresheaf M.val n
set_option hygiene true

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (M : Y.Modules) (n : ℕ)

private def exteriorRestrictOpenHom (U : X.Opens) :
    (P).obj (op U) ⟶ ((schemePresheafRestrict j).obj Q).obj (op U) :=
  exteriorModuleRestrict (j.appIso U).inv (𝟙 _) n

private theorem exteriorRestrictOpenHom_bijective (U : X.Opens) :
    Function.Bijective (exteriorRestrictOpenHom j M n U).hom :=
  exteriorModuleRestrict_bijective_of_ringIso (j.appIso U).inv _ n
    (ConcreteCategory.bijective_of_isIso (j.appIso U).inv) ⟨fun _ _ h ↦ h, fun x ↦ ⟨x, rfl⟩⟩

private def exteriorRestrictPresheafIso : P ≅ (schemePresheafRestrict j).obj Q :=
  PresheafOfModules.isoMk
    (fun U ↦ (LinearEquiv.ofBijective (exteriorRestrictOpenHom j M n U.unop).hom
      (exteriorRestrictOpenHom_bijective j M n U.unop)).toModuleIso)
    (fun U V f ↦ by
      apply ModuleCat.hom_ext
      apply exteriorPower.linearMap_ext (R := X.presheaf.obj U)
      apply AlternatingMap.ext
      intro v
      have hV := (congrArg (exteriorModuleRestrict (j.appIso V.unop).inv (𝟙 _) n)
        (exteriorModuleRestrict_mk (X.presheaf.map f) ((M.restrict j).val.map f) n v)).trans
        (exteriorModuleRestrict_mk (j.appIso V.unop).inv (𝟙 _) n
          (fun k ↦ (M.restrict j).val.map f (v k)))
      have hU := (congrArg (exteriorModuleRestrict (Y.presheaf.map (j.opensFunctor.op.map f))
          (M.val.map (j.opensFunctor.op.map f)) n)
        (exteriorModuleRestrict_mk (j.appIso U.unop).inv (𝟙 _) n v)).trans
        (exteriorModuleRestrict_mk (Y.presheaf.map (j.opensFunctor.op.map f))
          (M.val.map (j.opensFunctor.op.map f)) n v)
      exact hV.trans hU.symm)

/-- Exterior powers commute with restriction along an open immersion. -/
def schemeModuleExteriorRestrictIso :
    (schemeModuleExterior M n).restrict j ≅ schemeModuleExterior (M.restrict j) n :=
  (schemePresheafRestrictSheafificationIso j Q).symm ≪≫
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
      (exteriorRestrictPresheafIso j M n).symm

/-- The exterior restriction comparison takes a wedge of the restricted
module to the wedge of the same sections on the image open. -/
theorem schemeModuleExteriorRestrictIso_inv_toSheafify_mk (U : X.Opens)
    (v : Fin n → (M.restrict j).val.obj (op U)) :
    (schemeModuleExteriorRestrictIso j M n).inv.val.app (op U)
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology X) (P).presheaf).app (op U)
        (ModuleCat.exteriorPower.mk (R := Γ(X, U)) v)) =
    (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (Q).presheaf).app (op (j ''ᵁ U))
      (ModuleCat.exteriorPower.mk (R := Γ(Y, j ''ᵁ U))
        (fun i ↦ show M.val.obj (op (j ''ᵁ U)) from v i)) := by
  let a := (exteriorRestrictPresheafIso j M n).hom
  let z : (P).obj (op U) := ModuleCat.exteriorPower.mk (R := Γ(X, U)) v
  have h := schemePresheafRestrictSheafificationIso_map_toSheafify j a
  have h₁ := congr($(h).app (op U) z)
  have h₂ : a.app (op U) z = (show ((schemePresheafRestrict j).obj Q).obj (op U) from
      ModuleCat.exteriorPower.mk (R := Γ(Y, j ''ᵁ U))
        (fun i ↦ show M.val.obj (op (j ''ᵁ U)) from v i)) :=
    exteriorModuleRestrict_mk (j.appIso U).inv (𝟙 _) n v
  apply h₁.trans
  exact congrArg ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
    (Q).presheaf).app (op (j ''ᵁ U))) h₂

end Restrict

section Congruence

variable {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (n : ℕ)

private def exteriorPresheafCongrIso :
    exteriorPresheaf M.val n ≅ exteriorPresheaf N.val n := by
  let E := (SheafOfModules.forget X.ringCatSheaf).mapIso e
  let B (U : X.Opensᵒᵖ) : ModuleCat (X.presheaf.obj U) := M.val.obj U
  let C (U : X.Opensᵒᵖ) : ModuleCat (X.presheaf.obj U) := N.val.obj U
  let compIso (U : X.Opensᵒᵖ) : B U ≅ C U :=
    ⟨E.hom.app U, E.inv.app U, congrArg (fun k ↦ PresheafOfModules.Hom.app k U) E.hom_inv_id,
      congrArg (fun k ↦ PresheafOfModules.Hom.app k U) E.inv_hom_id⟩
  refine PresheafOfModules.isoMk (fun U ↦
    (ModuleCat.exteriorPower.functor (X.presheaf.obj U) n).mapIso (compIso U)) ?_
  intro U V f
  apply ModuleCat.hom_ext
  apply exteriorPower.linearMap_ext (R := X.presheaf.obj U)
  apply AlternatingMap.ext
  intro v
  change ModuleCat.exteriorPower.map (compIso V).hom n
      (exteriorModuleRestrict (X.presheaf.map f) (M.val.map f) n (ModuleCat.exteriorPower.mk v)) =
    exteriorModuleRestrict (X.presheaf.map f) (N.val.map f) n
      (ModuleCat.exteriorPower.map (compIso U).hom n (ModuleCat.exteriorPower.mk v))
  rw [exteriorModuleRestrict_mk, ModuleCat.exteriorPower.map_mk, ModuleCat.exteriorPower.map_mk,
    exteriorModuleRestrict_mk]
  congr 1
  funext k
  exact PresheafOfModules.naturality_apply E.hom f (v k)

/-- The exterior power of a scheme module is invariant under isomorphism. -/
def schemeModuleExteriorCongrIso :
    schemeModuleExterior M n ≅ schemeModuleExterior N n :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso (exteriorPresheafCongrIso e n)

/-- An isomorphism of scheme modules acts on exterior generators by its
section maps in each factor. -/
theorem schemeModuleExteriorCongrIso_hom_toSheafify_mk (U : X.Opens)
    (v : Fin n → M.val.obj (op U)) :
    (schemeModuleExteriorCongrIso e n).hom.val.app (op U)
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology X) (exteriorPresheaf M.val n).presheaf).app (op U)
        (ModuleCat.exteriorPower.mk (R := Γ(X, U)) v)) =
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (exteriorPresheaf N.val n).presheaf).app (op U)
      (ModuleCat.exteriorPower.mk (R := Γ(X, U)) (fun i ↦ e.hom.val.app (op U) (v i))) := by
  let P := exteriorPresheaf M.val n
  let Q := exteriorPresheaf N.val n
  let a := (exteriorPresheafCongrIso e n).hom
  let η (B : X.PresheafOfModules) := CategoryTheory.toSheafify (Opens.grothendieckTopology X) B.presheaf
  let F := PresheafOfModules.toPresheaf X.ringCatSheaf.obj
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let z : P.obj (op U) := ModuleCat.exteriorPower.mk (R := Γ(X, U)) v
  have h := congrArg (fun g ↦ F.map g) (adj.unit.naturality a)
  simp only [Functor.map_comp] at h
  change F.map a ≫ η Q = η P ≫
    (Scheme.Modules.toPresheaf X).map (schemeModuleExteriorCongrIso e n).hom at h
  have h₁ := (congr($(h).app (op U) z)).symm
  have h₂ : a.app (op U) z = (show Q.obj (op U) from
      ModuleCat.exteriorPower.mk (R := Γ(X, U)) (fun i ↦ e.hom.val.app (op U) (v i))) :=
    ModuleCat.exteriorPower.map_mk _ _
  exact h₁.trans (congrArg ((η Q).app (op U)) h₂)

end Congruence

end QtSelection.Geometry.Canonical
