import QtSelection.Geometry.Canonical.AffinePushforwardDualEvaluation
import QtSelection.Geometry.Canonical.SchemeModuleDualTensorInternalHom
import QtSelection.Geometry.Canonical.SchemeModuleTensorPullbackNaturality

/-!
# Evaluation of the native affine tensor of an internal dual
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

set_option hygiene false
local notation "B" => CommRingCat.of R
local notation "C" => CommRingCat.of A
local notation "U" => Spec (B)
local notation "V" => Spec (C)
local notation "p" => Spec.algebraMap R A
local notation "E" => (Scheme.Modules.pushforward (p)).obj (SheafOfModules.unit (V).ringCatSheaf)
local notation "O" => SheafOfModules.unit (U).ringCatSheaf
local notation "I" => schemeModuleInternalHom (E) (O)
local notation "D" => ModuleCat.of R (A →ₗ[R] R)
local notation "M" => ModuleCat.of R ((A →ₗ[R] R) ⊗[R] W)
local notation "WT" => tilde (R := B) W
local notation "DT" => tilde (R := B) (D)
local notation "Z" => schemeModuleTensor (I) (WT)
set_option hygiene true

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  [Module.Finite R A] [Module.Projective R A] (W : ModuleCat.{u} R)

/-- The affine twisted dual expressed as the associated tensor of its
ordinary linear dual with the twist module. -/
def affineTwistedDualAssociatedIso :
    Z ≅ tilde (M) :=
  schemeModuleTensorCongrIso («X» := U) (affinePushforwardUnitDualIsoTilde R A) (Iso.refl (WT)) ≪≫
    schemeModuleTensorTildeIso (R := B) (D) W

/-- The inverse comparison evaluates a native dual tensor by its usual
line-valued linear functional. -/
theorem affineTwistedDualAssociatedIso_inv_toOpen_eval (U₀ : (U).Opens)
    (t : M) (b : A) :
    schemeModuleInternalHomSectionEval (E) (WT) U₀
      ((schemeModuleDualTensorInternalHomMap (E) (WT)).app U₀
        ((affineTwistedDualAssociatedIso R A W).inv.app U₀ (tilde.toOpen (M) U₀ t)))
      ((affinePushforwardUnitIsoTilde R A).inv.app U₀ (tilde.toOpen (ModuleCat.of R A) U₀ b)) =
    tilde.toOpen W U₀ (dualTensorHom R A W t b) := by
  let d := affinePushforwardUnitDualIsoTilde R A
  let s := schemeModuleTensorTildeIso (R := B) (D) W
  let q := affinePushforwardUnitIsoTilde R A
  let f := schemeModuleDualTensorInternalHomMap (E) (WT)
  let g := (affineTwistedDualAssociatedIso R A W).inv
  let y := q.inv.app U₀ (tilde.toOpen (ModuleCat.of R A) U₀ b)
  let k := schemeModuleInternalHomSectionEval (E) (WT) U₀
  let H := dualTensorHom R A W
  change k (f.app U₀ (g.app U₀ (tilde.toOpen (M) U₀ t))) y = tilde.toOpen W U₀ (H t b)
  induction t using TensorProduct.inductionOn with
  | tmul τ w =>
    let τ₀ : (DT).val.obj (op U₀) := tilde.toOpen (D) U₀ τ
    let w₀ : (WT).val.obj (op U₀) := tilde.toOpen W U₀ w
    let z₀ := schemeModuleTensorSection (DT) (WT) U₀ τ₀ w₀
    let z₁ := schemeModuleTensorSection (I) (WT) U₀ (d.inv.app U₀ τ₀) w₀
    have h₁ : s.inv.app U₀ (tilde.toOpen (M) U₀ (τ ⊗ₜ[R] w)) = z₀ := by
      have he := schemeModuleTensorTildeIso_hom_toSheafify_tmul (D) W U₀ τ w
      change s.hom.app U₀ z₀ = _ at he
      exact (congrArg (s.inv.app U₀) he).symm.trans (congr($(s.hom_inv_id).app U₀ z₀))
    let a := schemeModuleTensorCongrIso («X» := U) d (Iso.refl (WT))
    have ha : a.inv = schemeModuleTensorMap d.inv (𝟙 (WT)) := rfl
    have h₂ : a.inv.app U₀ z₀ = z₁ := by
      rw [ha, schemeModuleTensorMap_app_tensorSection, Scheme.Modules.Hom.id_app]
      rfl
    have h₃ : g.app U₀ (tilde.toOpen (M) U₀ (τ ⊗ₜ[R] w)) = z₁ := by
      change a.inv.app U₀ (s.inv.app U₀ (tilde.toOpen (M) U₀ (τ ⊗ₜ[R] w))) = _
      exact (congrArg (a.inv.app U₀) h₁).trans h₂
    let r₀ : Γ(U, U₀) := tilde.toOpen (ModuleCat.of R R) U₀ (τ b)
    have h₄ : k (f.app U₀ z₁) y = r₀ • (w₀ : (WT).val.obj (op U₀)) :=
      (schemeModuleDualTensorInternalHomMap_app_tensorSection (E) (WT) U₀ (d.inv.app U₀ τ₀) w₀ y).trans
        (congrArg (fun r : Γ(U, U₀) ↦ r • (w₀ : (WT).val.obj (op U₀)))
          (affinePushforwardUnitDualIsoTilde_inv_toOpen_eval R A U₀ τ b))
    have h₅ : r₀ • (w₀ : (WT).val.obj (op U₀)) = tilde.toOpen W U₀ ((τ b) • w) :=
      ((tilde.toOpen W U₀).hom.map_smul (τ b) w).symm
    exact (congrArg (fun z ↦ k (f.app U₀ z) y) h₃).trans (h₄.trans h₅)
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]

end QtSelection.Geometry.Canonical
