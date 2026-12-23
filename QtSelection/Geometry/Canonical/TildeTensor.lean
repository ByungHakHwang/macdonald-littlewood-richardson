import QtSelection.Algebra.TensorProductLocalizationMap
import QtSelection.Geometry.Canonical.AffineSheafificationEvaluation
import QtSelection.Geometry.Canonical.TensorPairing

/-!
# Tensor products of associated module sheaves
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite PrimeSpectrum TopologicalSpace
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false

variable {R : CommRingCat.{u}} (M N : ModuleCat.{u} R)

local notation "SpecR" => Spec R
local notation "P" => schemeModuleTensorPresheaf (tilde M) (tilde N)
local notation "F" => specPresheafInModuleCat (P)
local notation "V" => ModuleCat.of R (M ⊗[R] N)

private def tildeOpenLinear (U : (Spec R).Opens) : M →ₗ[R] Γ(tilde M, U) :=
  (tilde.toOpen M U).hom

private def tildeTensorToOpenLinear (U : (Spec R).Opens) :
    M ⊗[R] N →ₗ[R] Γ(tilde M, U) ⊗[Γ(Spec R, U)] Γ(tilde N, U) :=
  QtSelection.Algebra.tensorProductBaseChangeMap (S := Γ(Spec R, U))
    (tildeOpenLinear M U) (tildeOpenLinear N U)

set_option backward.isDefEq.respectTransparency false in
private def tildeTensorToOpenHom (U : (Spec R).Opens) : V ⟶ (F).obj (op U) :=
  ModuleCat.ofHom (X := V) (Y := (F).obj (op U)) (tildeTensorToOpenLinear M N U)

local notation "toOpen[" U "]" => (tildeTensorToOpenHom M N U).hom

set_option backward.isDefEq.respectTransparency false in
private theorem tildeTensorToOpen_tmul (U : (Spec R).Opens) (m : M) (n : N) :
    toOpen[U] (m ⊗ₜ[R] n) =
      tildeOpenLinear M U m ⊗ₜ[Γ(SpecR, U)] tildeOpenLinear N U n :=
  QtSelection.Algebra.tensorProductBaseChangeMap_tmul _ _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem tildeTensorToOpen_isLocalizedModule (r : R) :
    IsLocalizedModule.Away r (toOpen[basicOpen r]) := by
  change IsLocalizedModule.Away r (tildeTensorToOpenLinear M N (basicOpen r))
  let : IsLocalizedModule.Away r (tildeOpenLinear M (basicOpen r)) :=
    inferInstanceAs (IsLocalizedModule.Away r (tilde.toOpen M (basicOpen r)).hom)
  let : IsLocalizedModule.Away r (tildeOpenLinear N (basicOpen r)) :=
    inferInstanceAs (IsLocalizedModule.Away r (tilde.toOpen N (basicOpen r)).hom)
  exact QtSelection.Algebra.isLocalizedModule_tensorProductBaseChangeMap
    (S := Γ(SpecR, basicOpen r)) (tildeOpenLinear M (basicOpen r))
    (tildeOpenLinear N (basicOpen r)) (Submonoid.powers r)

set_option backward.isDefEq.respectTransparency false in
private theorem tildeTensorToOpen_comp_restrict {U W : (Spec R).Opens} (h : W ⟶ U) :
    ((F).map h.op).hom.comp (toOpen[U]) = toOpen[W] := by
  apply TensorProduct.ext'
  intro m n
  rw [LinearMap.comp_apply, tildeTensorToOpen_tmul, tildeTensorToOpen_tmul]
  change (P).map h.op (tildeOpenLinear M U m ⊗ₜ[Γ(SpecR, U)] tildeOpenLinear N U n) = _
  let m' : Γ(tilde M, W) := (tilde M).val.map h.op (tildeOpenLinear M U m)
  let n' : Γ(tilde N, W) := (tilde N).val.map h.op (tildeOpenLinear N U n)
  change m' ⊗ₜ[Γ(SpecR, W)] n' = _
  exact congrArg₂ (TensorProduct.tmul (Γ(SpecR, W)))
    (congrArg (fun f ↦ f.hom m) (tilde.toOpen_res M U W h))
    (congrArg (fun f ↦ f.hom n) (tilde.toOpen_res N U W h))

private theorem tildeTensorToTop_isLocalizedModule :
    IsLocalizedModule.Away (1 : R) (toOpen[⊤]) := by
  have hu : (basicOpen (1 : R) : (Spec R).Opens) = ⊤ := basicOpen_one
  exact (congrArg (fun U : (Spec R).Opens ↦ IsLocalizedModule.Away (1 : R) (toOpen[U])) hu) ▸
    tildeTensorToOpen_isLocalizedModule M N (1 : R)

private theorem id_isLocalizedModule_powers_one (A : ModuleCat.{u} R) :
    IsLocalizedModule.Away (1 : R) (LinearMap.id (R := R) (M := A)) := by
  let : IsLocalization (Submonoid.powers (1 : R)) R := IsLocalization.self (by
    rw [Submonoid.powers_one]
    exact bot_le)
  exact isLocalizedModule_id (Submonoid.powers (1 : R)) A R

private def tildeTensorTopEquiv : V ≃ₗ[R] (F).obj (op ⊤) := by
  let : IsLocalizedModule.Away (1 : R) (toOpen[⊤]) := tildeTensorToTop_isLocalizedModule M N
  let : IsLocalizedModule.Away (1 : R) (LinearMap.id (R := R) (M := V)) :=
    id_isLocalizedModule_powers_one (V)
  exact IsLocalizedModule.linearEquiv (Submonoid.powers (1 : R)) LinearMap.id (toOpen[⊤])

set_option backward.isDefEq.respectTransparency false in
private theorem tildeTensorRestriction_isLocalizedModule (r : R) :
    IsLocalizedModule.Away r (specPresheafBasicOpenRestriction (P) r) := by
  let e := tildeTensorTopEquiv M N
  have he : e.toLinearMap = toOpen[⊤] := by
    let : IsLocalizedModule.Away (1 : R) (toOpen[⊤]) := tildeTensorToTop_isLocalizedModule M N
    let : IsLocalizedModule.Away (1 : R) (LinearMap.id (R := R) (M := V)) :=
      id_isLocalizedModule_powers_one (V)
    exact LinearMap.ext fun z ↦ IsLocalizedModule.linearEquiv_apply
      (Submonoid.powers (1 : R)) LinearMap.id (toOpen[⊤]) z
  have h := tildeTensorToOpen_comp_restrict M N (homOfLE (le_top : basicOpen r ≤ ⊤))
  have hComp : (specPresheafBasicOpenRestriction (P) r).comp e.toLinearMap =
      toOpen[basicOpen r] := by
    rw [he]
    exact h
  apply (IsLocalizedModule.comp_iff_of_bijective_right _ _ e.bijective).mp
  rw [hComp]
  exact tildeTensorToOpen_isLocalizedModule M N r

/-- Sheafifying the sectionwise tensor product of associated module sheaves
agrees with the sheaf associated to the tensor product of the modules. -/
def schemeModuleTensorTildeIso :
    schemeModuleTensor (tilde M) (tilde N) ≅ tilde (V) :=
  specPresheafSheafificationIsoTilde (P) (tildeTensorRestriction_isLocalizedModule M N) ≪≫
    (tilde.functor R).mapIso (tildeTensorTopEquiv M N).symm.toModuleIso

set_option backward.isDefEq.respectTransparency false in
/-- Under the associated-module tensor comparison, local pure tensors of
module generators are the local representatives of the original tensors. -/
theorem schemeModuleTensorTildeIso_hom_toSheafify_tmul (U : (Spec R).Opens) (m : M) (n : N) :
    (schemeModuleTensorTildeIso M N).hom.val.app (op U)
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology (Spec R)) (P).presheaf).app (op U)
          ((show Γ(tilde M, U) from tilde.toOpen M U m) ⊗ₜ[Γ(Spec R, U)]
            (show Γ(tilde N, U) from tilde.toOpen N U n))) =
      tilde.toOpen (V) U (m ⊗ₜ[R] n) := by
  let e := tildeTensorTopEquiv M N
  let p : V := m ⊗ₜ[R] n
  let f := (homOfLE (le_top : U ≤ ⊤)).op
  have hTop : e p = toOpen[⊤] p := by
    let : IsLocalizedModule.Away (1 : R) (toOpen[⊤]) := tildeTensorToTop_isLocalizedModule M N
    let : IsLocalizedModule.Away (1 : R) (LinearMap.id (R := R) (M := V)) :=
      id_isLocalizedModule_powers_one V
    exact IsLocalizedModule.linearEquiv_apply (Submonoid.powers (1 : R)) LinearMap.id (toOpen[⊤]) p
  have hRes : (P).map f (e p) = (show Γ(tilde M, U) from tilde.toOpen M U m) ⊗ₜ[Γ(Spec R, U)]
      (show Γ(tilde N, U) from tilde.toOpen N U n) := by
    have h := DFunLike.congr_fun (tildeTensorToOpen_comp_restrict M N f.unop) p
    change (P).map f (toOpen[⊤] p) = toOpen[U] p at h
    rw [hTop]
    exact h.trans (tildeTensorToOpen_tmul M N U m n)
  let E := specPresheafSheafificationIsoTilde (P) (tildeTensorRestriction_isLocalizedModule M N)
  let β := (tilde.functor R).map e.symm.toModuleIso.hom
  change β.val.app (op U) (E.hom.val.app (op U) _) = _
  rw [← hRes, specPresheafSheafificationIsoTilde_open_restriction]
  have hβ := congr($(tilde.toOpen_map_app e.symm.toModuleIso.hom U) (e p))
  change β.val.app (op U) (tilde.toOpen ((F).obj (op ⊤)) U (e p)) =
    tilde.toOpen V U (e.symm (e p)) at hβ
  rw [hβ, LinearEquiv.symm_apply_apply]

end QtSelection.Geometry.Canonical
