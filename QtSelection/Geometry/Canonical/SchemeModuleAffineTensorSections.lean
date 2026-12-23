import QtSelection.Geometry.Canonical.ClosedImmersionAffinePushforwardEvaluation
import QtSelection.Geometry.Canonical.SchemeModuleTensorPullbackNaturality
import QtSelection.Geometry.Canonical.TensorOpenRestriction

/-!
# Sections of a tensor product on an affine open
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

open Stacks.AlgebraicGeometry.QuasicoherentBaseChange

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

private theorem tensorSection_restrict {X : Scheme.{u}} (M N : X.Modules)
    {W U : X.Opens} (f : W ⟶ U) (m : Γ(M, U)) (n : Γ(N, U)) :
    (schemeModuleTensor M N).val.map f.op (schemeModuleTensorSection M N U m n) =
      schemeModuleTensorSection M N W (M.val.map f.op m) (N.val.map f.op n) := by
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    (schemeModuleTensorPresheaf M N)
  exact (PresheafOfModules.naturality_apply η f.op (m ⊗ₜ[Γ(X, U)] n)).symm

set_option hygiene false
local notation "RingU" => Γ(X, U)
local notation "j" => hU.fromSpec
local notation "P" => ModuleCat.of RingU Γ(M, U)
local notation "Q" => ModuleCat.of RingU Γ(N, U)
local notation "B" => ModuleCat.of RingU (Γ(M, U) ⊗[RingU] Γ(N, U))
local notation "T" => schemeModuleTensor M N
local notation "G" => moduleSpecΓFunctor (R := RingU)
set_option hygiene true

variable {X : Scheme.{u}} (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
  {U : X.Opens} (hU : IsAffineOpen U)

private def affineTensorChartIso : tilde (B) ≅ (T).restrict j :=
  (schemeModuleTensorTildeIso (P) (Q)).symm ≪≫
    schemeModuleTensorCongrIso (quasicoherentRestrictFromSpecIsoTildeSections M hU).symm
      (quasicoherentRestrictFromSpecIsoTildeSections N hU).symm ≪≫
    (schemeModuleTensorRestrictIso j M N).symm

private theorem affineTensorChartIso_hom_toOpen_tmul (W : (Spec RingU).Opens)
    (m : Γ(M, U)) (n : Γ(N, U)) :
    (affineTensorChartIso M N hU).hom.app W (tilde.toOpen (B) W (m ⊗ₜ[RingU] n)) =
      schemeModuleTensorSection M N (j ''ᵁ W)
        (M.presheaf.map (homOfLE (fromSpec_image_le hU W)).op m)
        (N.presheaf.map (homOfLE (fromSpec_image_le hU W)).op n) := by
  let τ := schemeModuleTensorTildeIso (P) (Q)
  let eM := quasicoherentRestrictFromSpecIsoTildeSections M hU
  let eN := quasicoherentRestrictFromSpecIsoTildeSections N hU
  let eR := schemeModuleTensorRestrictIso j M N
  let m₀ : Γ(tilde (P), W) := tilde.toOpen (P) W m
  let n₀ : Γ(tilde (Q), W) := tilde.toOpen (Q) W n
  let t := schemeModuleTensorSection (tilde (P)) (tilde (Q)) W m₀ n₀
  have hτ : τ.hom.app W t = tilde.toOpen (B) W (m ⊗ₜ[RingU] n) :=
    schemeModuleTensorTildeIso_hom_toSheafify_tmul (P) (Q) W m n
  have hInv : τ.inv.app W (tilde.toOpen (B) W (m ⊗ₜ[RingU] n)) = t := by
    have hId : τ.inv.app W (τ.hom.app W t) = t := by
      simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app, AddCommGrpCat.comp_apply,
        AddCommGrpCat.id_apply] using congrArg (fun f ↦ f.app W t) τ.hom_inv_id
    exact (congrArg (τ.inv.app W) hτ).symm.trans hId
  change eR.inv.app W ((schemeModuleTensorMap eM.inv eN.inv).app W
    (τ.inv.app W (tilde.toOpen (B) W (m ⊗ₜ[RingU] n)))) = _
  rw [hInv]
  change eR.inv.app W ((schemeModuleTensorMap eM.inv eN.inv).app W
    (schemeModuleTensorSection (tilde (P)) (tilde (Q)) W m₀ n₀)) = _
  rw [schemeModuleTensorMap_app_tensorSection]
  have hR := schemeModuleTensorRestrictIso_inv_toSheafify_tmul j M N W
    (eM.inv.app W m₀) (eN.inv.app W n₀)
  exact hR.trans (congrArg₂ (schemeModuleTensorSection M N (j ''ᵁ W))
    (quasicoherentRestrictFromSpecIsoTildeSections_inv_toOpen M hU W m)
    (quasicoherentRestrictFromSpecIsoTildeSections_inv_toOpen N hU W n))

/-- On an affine open, the tensor product of sections of two quasi-coherent
modules is the module of sections of their tensor sheaf. -/
def schemeModuleAffineTensorSectionsIso :
    B ≅ ModuleCat.of RingU Γ(T, U) :=
  (tilde.toTildeΓNatIso (R := RingU)).app (B) ≪≫
    (G).mapIso (affineTensorChartIso M N hU) ≪≫
    (schemeModuleFromSpecTopSectionEquiv (T) hU).toModuleIso

/-- A pure tensor of affine sections maps to the actual tensor section. -/
@[simp]
theorem schemeModuleAffineTensorSectionsIso_hom_tmul (m : Γ(M, U)) (n : Γ(N, U)) :
    (schemeModuleAffineTensorSectionsIso M N hU).hom (m ⊗ₜ[RingU] n) =
      schemeModuleTensorSection M N U m n := by
  let W : (Spec RingU).Opens := ⊤
  let hTop : j ''ᵁ W = U := ((j).image_top_eq_opensRange).trans hU.opensRange_fromSpec
  let f : j ''ᵁ W ⟶ U := eqToHom hTop
  let e := schemeModuleFromSpecTopSectionEquiv (T) hU
  apply e.symm.injective
  change e.symm (e ((affineTensorChartIso M N hU).hom.app W
    (tilde.toOpen (B) W (m ⊗ₜ[RingU] n)))) = e.symm (schemeModuleTensorSection M N U m n)
  rw [LinearEquiv.symm_apply_apply, affineTensorChartIso_hom_toOpen_tmul]
  change _ = (schemeModuleFromSpecTopSectionEquiv (T) hU).symm _
  rw [schemeModuleFromSpecTopSectionEquiv_symm_apply]
  change _ = (T).val.map f.op (schemeModuleTensorSection M N U m n)
  rw [tensorSection_restrict]
  exact congrArg₂ (schemeModuleTensorSection M N (j ''ᵁ W))
    (congrArg (fun t ↦ M.presheaf.map t.op m) (Subsingleton.elim _ f))
    (congrArg (fun t ↦ N.presheaf.map t.op n) (Subsingleton.elim _ f))

end QtSelection.Geometry.Canonical
