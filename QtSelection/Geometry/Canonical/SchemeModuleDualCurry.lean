import QtSelection.Geometry.Canonical.SchemeModuleDualHomStalk
import QtSelection.Geometry.Canonical.SchemeModuleTensorUnit

/-!
# Evaluation and currying for the internal dual of a scheme module
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite PresheafOfModules
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

variable {X : Scheme.{u}} (M : X.Modules)

local notation "O" => SheafOfModules.unit X.ringCatSheaf
local notation "D" => schemeModuleInternalHom M (O)

/-- The actual evaluation pairing of the internal dual with its module. -/
def schemeModuleDualEvaluation : schemeModuleTensor (D) M ⟶ O :=
  schemeModuleTensorPairing (D) M (fun U ↦ schemeModuleInternalHomSectionEval M (O) U)
    (fun i x m ↦ (schemeModuleInternalHomSectionEval_restriction i.unop x m).symm)

theorem schemeModuleDualEvaluation_app_tensorSection (U : X.Opens)
    (x : Γ(D, U)) (m : Γ(M, U)) :
    (schemeModuleDualEvaluation M).app U (schemeModuleTensorSection (D) M U x m) =
      schemeModuleInternalHomSectionEval M (O) U x m := by
  let S := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let P := schemeModuleTensorPresheaf (D) M
  let v := schemeModuleTensorPairingPresheafHom (D) M
    (fun U ↦ schemeModuleInternalHomSectionEval M (O) U)
    (fun i x m ↦ (schemeModuleInternalHomSectionEval_restriction i.unop x m).symm)
  have h : S.unit.app P ≫ (schemeModuleDualEvaluation M).val = v := by
    let E := PresheafOfModules.sheafificationHomEquiv («P» := P) (F := O) (𝟙 X.ringCatSheaf.obj)
    have he : E (schemeModuleDualEvaluation M) = v := E.apply_symm_apply v
    exact (S.homEquiv_unit P (O) (schemeModuleDualEvaluation M)).symm.trans he
  change (S.unit.app P ≫ (schemeModuleDualEvaluation M).val).app (op U) (x ⊗ₜ[Γ(X, U)] m) = _
  rw [h]
  exact TensorProduct.lift.tmul x m

variable {H : X.Modules} (a : schemeModuleTensor H M ⟶ SheafOfModules.unit X.ringCatSheaf)

local notation "T" => schemeModuleTensorPresheaf H M

private def schemeModuleDualCurryPresheafMap : T ⟶ (O).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (T) ≫ a.val

local notation "a₀" => schemeModuleDualCurryPresheafMap M a

private def schemeModuleDualCurryFamily (U : X.Opens) (h : Γ(H, U)) : Γ(D, U) :=
  ⟨fun V i ↦ ((a₀).app V).hom.comp (TensorProduct.mk (X.presheaf.obj V)
    (H.val.obj V) (M.val.obj V) (H.val.map i h)), by
      intro V W i j m
      change (O).val.map j ((a₀).app V (H.val.map i h ⊗ₜ[X.presheaf.obj V] m)) =
        (a₀).app W (H.val.map (i ≫ j) h ⊗ₜ[X.presheaf.obj W] M.val.map j m)
      refine (PresheafOfModules.naturality_apply (a₀) j _).symm.trans ?_
      apply congrArg ((a₀).app W)
      rw [H.val.map_comp_apply]
      rfl⟩

private theorem schemeModuleDualCurryFamily_apply (U : X.Opens) (h : Γ(H, U))
    {V : X.Opensᵒᵖ} (i : op U ⟶ V) (m : M.val.obj V) :
    (schemeModuleDualCurryFamily M a U h).1 i m =
      (a₀).app V (H.val.map i h ⊗ₜ[X.presheaf.obj V] m) := rfl

private def schemeModuleDualCurryComponent (U : X.Opens) : H.val.obj (op U) ⟶ (D).val.obj (op U) := by
  let R : CommRingCat.{u} := Γ(X, U)
  let P : ModuleCat.{u} R := H.val.obj (op U)
  let Q : ModuleCat.{u} R := (D).val.obj (op U)
  exact ModuleCat.ofHom (X := P) (Y := Q) {
    toFun := schemeModuleDualCurryFamily M a U
    map_add' x y := by
      apply PresheafOfModules.InternalHom.naturalFamilies_ext
      intro V i m
      change _ = (schemeModuleDualCurryFamily M a U x).1 i m +
        (schemeModuleDualCurryFamily M a U y).1 i m
      simp only [schemeModuleDualCurryFamily_apply, map_add, TensorProduct.add_tmul]
    map_smul' r h := by
      apply PresheafOfModules.InternalHom.naturalFamilies_ext
      intro V i m
      change _ = X.presheaf.map i r • (schemeModuleDualCurryFamily M a U h).1 i m
      simp only [schemeModuleDualCurryFamily_apply]
      let z : H.val.obj V := H.val.map i h
      let s : X.presheaf.obj V := X.presheaf.map i r
      have hz : (show H.val.obj V from H.val.map i (r • h)) = s • z := H.val.map_smul i r h
      exact (congrArg (fun k : H.val.obj V ↦ (a₀).app V (k ⊗ₜ[X.presheaf.obj V] m)) hz).trans
        ((congrArg ((a₀).app V) (TensorProduct.smul_tmul' s z m).symm).trans
          (((a₀).app V).hom.map_smul s (z ⊗ₜ[X.presheaf.obj V] m))) }

/-- Currying a pairing defines an actual morphism into the internal dual. -/
def schemeModuleDualCurry : H ⟶ schemeModuleInternalHom M (O) :=
  ⟨{
    app U := schemeModuleDualCurryComponent M a U.unop
    naturality {U V} i := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro h
      apply PresheafOfModules.InternalHom.naturalFamilies_ext
      intro W j m
      change (schemeModuleDualCurryFamily M a V.unop (H.val.map i h)).1 j m =
        (schemeModuleDualCurryFamily M a U.unop h).1 (i ≫ j) m
      rw [schemeModuleDualCurryFamily_apply, schemeModuleDualCurryFamily_apply, H.val.map_comp_apply] }⟩

/-- Evaluating the curried morphism recovers the given pairing on sections. -/
@[simp]
theorem schemeModuleDualCurry_app_eval (U : X.Opens) (h : Γ(H, U)) (m : Γ(M, U)) :
    schemeModuleInternalHomSectionEval M (O) U ((schemeModuleDualCurry M a).app U h) m =
      a.app U (schemeModuleTensorSection H M U h m) := by
  change (schemeModuleDualCurryFamily M a U h).1 (𝟙 (op U)) m = _
  rw [schemeModuleDualCurryFamily_apply, H.val.map_id]
  rfl

end QtSelection.Geometry.Canonical
