import QtSelection.Geometry.Canonical.SchemeModulePullbackOpenSquareSection
import QtSelection.Geometry.Canonical.TildeAffinePullbackUnit
import QtSelection.Upstream.Stacks.AffineModuleLocalization

/-!
# Extension of scalars by the actual pullback unit on affine opens
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4500

open AlgebraicGeometry CategoryTheory Opposite
open scoped ChangeOfRings TensorProduct

namespace QtSelection.Geometry.Canonical

open Stacks.AlgebraicGeometry.QuasicoherentBaseChange

universe u

section Sections

variable {X : Scheme.{u}} (M : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)

local notation "RingX" => Γ(X, U)
local notation "i" => hU.fromSpec
local notation "Mi" => M.restrict (i)
local notation "P" => ModuleCat.of (RingX) Γ(M, U)
local notation "G" => moduleSpecΓFunctor (R := RingX)

theorem schemeModuleFromSpec_image_top : (i) ''ᵁ (⊤ : (Spec RingX).Opens) = U :=
  ((i).image_top_eq_opensRange).trans hU.opensRange_fromSpec

/-- The affine chart's global sections with their native scalars agree with
the original sections over its image. -/
def schemeModuleFromSpecTopSectionEquiv : (G).obj (Mi) ≃ₗ[RingX] P :=
  (restrictSectionsEquiv M hU ⊤).trans
    (sectionsCongrSelf M (schemeModuleFromSpec_image_top hU) (fromSpec_image_le hU ⊤))

theorem schemeModuleFromSpecTopSectionEquiv_symm_apply (m : P) :
    (schemeModuleFromSpecTopSectionEquiv M hU).symm m =
      schemeModuleRestrictionTopSection (i) M (schemeModuleFromSpec_image_top hU) m := rfl

variable [(M.restrict hU.fromSpec).IsQuasicoherent]

private def moduleRestrictFromSpecIsoTilde : (Mi) ≅ tilde (P) :=
  (asIso (Mi).fromTildeΓ).symm ≪≫ (tilde.functor RingX).mapIso (schemeModuleFromSpecTopSectionEquiv M hU).toModuleIso

private theorem moduleRestrictFromSpecIsoTilde_hom_app_top (m : P) :
    (moduleRestrictFromSpecIsoTilde M hU).hom.app ⊤ ((schemeModuleFromSpecTopSectionEquiv M hU).symm m) =
      tilde.toOpen (P) ⊤ m := by
  let T := tilde.adjunction (R := RingX)
  let e := (schemeModuleFromSpecTopSectionEquiv M hU).toModuleIso
  let q := asIso (Mi).fromTildeΓ
  have hq : (T).unit.app ((G).obj (Mi)) = (G).map q.inv := by
    rw [← cancel_mono ((G).map q.hom)]
    exact ((T).right_triangle_components (Mi)).trans (by
      rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id])
  have h : (T).unit.app ((G).obj (Mi)) ≫ (G).map ((tilde.functor RingX).map e.hom) =
      e.hom ≫ (T).unit.app (P) := ((T).unit.naturality e.hom).symm
  have h' : e.inv ≫ (G).map (moduleRestrictFromSpecIsoTilde M hU).hom = (T).unit.app (P) := by
    change e.inv ≫ (G).map (q.inv ≫ (tilde.functor RingX).map e.hom) = _
    rw [CategoryTheory.Functor.map_comp, ← hq, h, Iso.inv_hom_id_assoc]
  exact congrArg (fun k : P ⟶ (G).obj (tilde P) ↦ k m) h'

end Sections

section Pullback

set_option hygiene false
local notation "V" => f ⁻¹ᵁ U
local notation "i" => hU.fromSpec
local notation "j" => hV.fromSpec
local notation "RingX" => Γ(X, U)
local notation "RingY" => Γ(Y, (V))
local notation "k" => f.app U
local notation "g" => Spec.map (k)
local notation "L" => Scheme.Modules.pullback f
local notation "L'" => Scheme.Modules.pullback (g)
local notation "M₀" => ModuleCat.of (RingX) Γ(M, U)
local notation "M₁" => ModuleCat.of (RingY) Γ((L).obj M, (V))
local notation "E" => (ModuleCat.extendScalars (k).hom).obj (M₀)
set_option hygiene true

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens}
  (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))
  (M : X.Modules) [(M.restrict hU.fromSpec).IsQuasicoherent]

include hU hV in
/-- On an affine open with affine preimage, the actual pullback unit on a
quasicoherent module is extension of the section ring's scalars. -/
theorem schemeModulePullbackSectionIsBaseChange_of_affineOpen :
    schemeModulePullbackSectionIsBaseChange f M U := by
  let c := fromSpec_comp_eq_specMap_app_comp_fromSpec f hU hV
  let eSq := (schemeModulePullbackOpenSquareIso f (g) (i) (j) c).app M
  let eM := moduleRestrictFromSpecIsoTilde M hU
  let eV := schemeModuleFromSpecTopSectionEquiv ((L).obj M) hV
  let p := tildePullbackAffineIso (k) (M₀)
  let e := eSq ≪≫ (L').mapIso eM ≪≫ p
  let e₁ : M₁ ≃ₗ[RingY] E := eV.symm.trans
    (((moduleSpecΓFunctor (R := RingY)).mapIso e).toLinearEquiv.trans (tilde.isoTop E).toLinearEquiv.symm)
  let _ : Algebra RingX RingY := (k).hom.toAlgebra
  let _ : Module RingX M₁ := Module.compHom (M₁) (k).hom
  let _ : IsScalarTower RingX RingY M₁ := IsScalarTower.of_compHom RingX RingY (M₁)
  let q := extendScalarsAlongAlgebraMapIso RingX RingY (M₀)
  let u : M₀ →ₗ[RingX] M₁ := (schemeModulePullbackSectionHom f M U).hom
  change IsBaseChange RingY u
  apply IsBaseChange.of_equiv (q.toLinearEquiv.symm.trans e₁.symm)
  intro m
  apply e₁.injective
  have he : e.hom.app ⊤ (eV.symm (u m)) = tilde.toOpen (E) ⊤ ((1 : RingY) ⊗ₜ[RingX,(k).hom] m) := by
    let x := (schemeModuleFromSpecTopSectionEquiv M hU).symm m
    have hs := schemeModulePullbackOpenSquareIso_hom_top_unit f (g) (i) (j) c M U
      (schemeModuleFromSpec_image_top hU) (schemeModuleFromSpec_image_top hV) m
    simp only [← schemeModuleFromSpecTopSectionEquiv_symm_apply] at hs
    have hs' : eSq.hom.app ⊤ (eV.symm (u m)) =
        schemeModulePullbackSectionHom (g) (M.restrict (i)) ⊤ x := hs
    have hn := congrArg (fun a : M.restrict (i) ⟶
        (Scheme.Modules.pushforward (g)).obj ((L').obj (tilde (M₀))) ↦ a.val.app (op ⊤) x)
      ((Scheme.Modules.pullbackPushforwardAdjunction (g)).unit.naturality eM.hom)
    change p.hom.app ⊤ (((L').map eM.hom).app ⊤ (eSq.hom.app ⊤ (eV.symm (u m)))) = _
    rw [hs']
    rw [show ((L').map eM.hom).app ⊤ (schemeModulePullbackSectionHom (g) (M.restrict (i)) ⊤ x) =
      schemeModulePullbackSectionHom (g) (tilde (M₀)) ⊤ (eM.hom.app ⊤ x) from hn.symm,
      moduleRestrictFromSpecIsoTilde_hom_app_top]
    exact tildePullbackAffineIso_hom_top_unit (k) (M₀) m
  have he₁ : e₁ (u m) = ((1 : RingY) ⊗ₜ[RingX,(k).hom] m) := by
    change (tilde.isoTop E).inv (e.hom.app ⊤ (eV.symm (u m))) = _
    rw [he]
    exact (tilde.isoTop E).toLinearEquiv.symm_apply_apply _
  rw [LinearEquiv.trans_apply, he₁]
  exact (e₁.apply_symm_apply _).trans (by rfl)

end Pullback

end QtSelection.Geometry.Canonical
