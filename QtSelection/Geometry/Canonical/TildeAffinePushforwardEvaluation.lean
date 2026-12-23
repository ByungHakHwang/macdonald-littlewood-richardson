import QtSelection.Geometry.Canonical.TildeAffinePushforward

/-!
# Evaluation of the associated-module comparison for affine direct image
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {R A : CommRingCat.{u}} (f : R ⟶ A) (M : ModuleCat.{u} A)

local notation "p" => Spec.map f
local notation "M_R" => (ModuleCat.restrictScalars f.hom).obj M
local notation "N" => (Scheme.Modules.pushforward p).obj (tilde M)

private def affinePushforwardTopIso :
    (moduleSpecΓFunctor (R := R)).obj (N) ≅
      (ModuleCat.restrictScalars f.hom).obj ((moduleSpecΓFunctor (R := A)).obj (tilde M)) :=
  let F := TopCat.Sheaf.forget (ModuleCat R) (Spec R) ⋙
    (evaluation (Spec R).Opensᵒᵖ (ModuleCat R)).obj (op ⊤)
  F.mapIso ((pushforwardCompModulesSpecToSheafIso f).app (tilde M))

private def affinePushforwardTopHom : M_R ⟶ (moduleSpecΓFunctor (R := R)).obj (N) :=
  ((ModuleCat.restrictScalars f.hom).mapIso ((tilde.toTildeΓNatIso (R := A)).app M)).hom ≫
    (affinePushforwardTopIso f M).inv

private theorem affinePushforwardTopHom_apply (m : M_R) :
    affinePushforwardTopHom f M m = (tilde.toOpen M ⊤) (show M from m) := rfl

/-- The affine direct-image comparison on a generator is the original
module generator on the preimage open. -/
theorem tildePushforwardAffineIso_inv_toOpen (U : (Spec R).Opens) (m : M_R) :
    (tildePushforwardAffineIso f M).inv.val.app (op U) (tilde.toOpen M_R U m) =
      tilde.toOpen M (p ⁻¹ᵁ U) (show M from m) := by
  let t := affinePushforwardTopHom f M
  let z := tilde.toOpen M_R U m
  let j := (N).fromTildeΓ.val.app (op U)
  have h₁ : ((tilde.functor R).map t).val.app (op U) z =
      tilde.toOpen ((moduleSpecΓFunctor (R := R)).obj (N)) U (t m) :=
    congr($(tilde.toOpen_map_app t U) m)
  have h₂ : j (tilde.toOpen ((moduleSpecΓFunctor (R := R)).obj (N)) U (t m)) =
      (N).val.map (homOfLE (le_top : U ≤ ⊤)).op (t m) :=
    congr($((N).toOpen_fromTildeΓ_app U) (t m))
  calc
    _ = (N).val.map (homOfLE (le_top : U ≤ ⊤)).op (t m) := (congrArg j h₁).trans h₂
    _ = (tilde M).val.map (homOfLE (le_top : p ⁻¹ᵁ U ≤ ⊤)).op
        (tilde.toOpen M ⊤ (show M from m)) := by rw [show t m = _ from affinePushforwardTopHom_apply f M m]; rfl
    _ = _ := congr($(tilde.toOpen_res M ⊤ (p ⁻¹ᵁ U) (homOfLE le_top)) (show M from m))

end QtSelection.Geometry.Canonical
