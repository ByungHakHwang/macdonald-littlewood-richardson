import QtSelection.Geometry.Canonical.SchemeModuleTensorPullback
import QtSelection.Geometry.Canonical.SchemeModuleDualCurry

/-!
# Pullback of the evaluation pairing for an internal dual
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

local notation "O[" Z "]" => SheafOfModules.unit (Z).ringCatSheaf

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

local notation "L" => Scheme.Modules.pullback f
local notation "P" => Scheme.Modules.pushforward f
local notation "A" => Scheme.Modules.pullbackPushforwardAdjunction f
/-- The unit of pullback on the structure module is the actual scheme
map on rings of sections. -/
theorem schemeModulePullbackUnitIso_hom_section (U : X.Opens) (r : Γ(X, U)) :
    (schemeModulePullbackUnitIso f).hom.app (f ⁻¹ᵁ U)
      (schemeModulePullbackSectionHom f (O[X]) U r) = f.app U r := by
  let iso := schemeModulePullbackUnitIso f
  have he : (A).homEquiv (O[X]) (O[Y]) iso.hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit f.toRingCatSheafHom
  have hu := ((A).homEquiv_unit (O[X]) (O[Y]) iso.hom).symm.trans he
  exact congrArg (fun m : O[X] ⟶ (P).obj (O[Y]) ↦ m.val.app (op U) r) hu

variable (M : X.Modules)

local notation "D" => schemeModuleInternalHom M (O[X])
local notation "C" => schemeModuleTensor (D) M
local notation "D'" => schemeModuleInternalHom ((L).obj M) (O[Y])

variable [IsIso (schemeModuleTensorPullbackMap f
  (schemeModuleInternalHom M (SheafOfModules.unit X.ringCatSheaf)) M)]

/-- The morphism from the pullback of the internal dual to the internal dual
of the pullback is the curry of the pulled-back evaluation pairing. -/
def schemeModuleInternalDualPullbackMap : (L).obj (D) ⟶ D' :=
  schemeModuleDualCurry ((L).obj M)
    (inv (schemeModuleTensorPullbackMap f (D) M) ≫
      (L).map (schemeModuleDualEvaluation M) ≫ (schemeModulePullbackUnitIso f).hom)

/-- The dual comparison evaluated on the pullback-unit images of two
sections is the original evaluation extended by the actual ring map. -/
theorem schemeModuleInternalDualPullbackMap_eval_unit (U : X.Opens)
    (φ : Γ(D, U)) (m : Γ(M, U)) :
    schemeModuleInternalHomSectionEval ((L).obj M) (O[Y]) (f ⁻¹ᵁ U)
      ((schemeModuleInternalDualPullbackMap f M).app (f ⁻¹ᵁ U)
        (schemeModulePullbackSectionHom f (D) U φ))
      (schemeModulePullbackSectionHom f M U m) =
    f.app U (schemeModuleInternalHomSectionEval M (O[X]) U φ m) := by
  let V := f ⁻¹ᵁ U
  let t := schemeModuleTensorSection (D) M U φ m
  let w := schemeModulePullbackSectionHom f (C) U t
  let τ := schemeModuleTensorPullbackMap f (D) M
  let ev := schemeModuleDualEvaluation M
  let un := (schemeModulePullbackUnitIso f).hom
  have hT := schemeModuleTensorPullbackMap_app_unit_tensorSection f (D) M U φ m
  have hN : ((L).map ev).app V w = schemeModulePullbackSectionHom f (O[X]) U (ev.app U t) :=
    congrArg (fun k : C ⟶ (P).obj ((L).obj (O[X])) ↦ k.app U t)
      ((A).unit.naturality ev).symm
  rw [schemeModuleInternalDualPullbackMap, schemeModuleDualCurry_app_eval, ← hT]
  change (inv τ ≫ (L).map ev ≫ un).app V (τ.app V w) = _
  have h : (τ ≫ inv τ ≫ (L).map ev ≫ un).app V w =
      ((L).map ev ≫ un).app V w := by rw [IsIso.hom_inv_id_assoc]
  change (τ ≫ inv τ ≫ (L).map ev ≫ un).app V w = _
  rw [h]
  change un.app V (((L).map ev).app V w) = _
  rw [hN, schemeModulePullbackUnitIso_hom_section, schemeModuleDualEvaluation_app_tensorSection]

end QtSelection.Geometry.Canonical
