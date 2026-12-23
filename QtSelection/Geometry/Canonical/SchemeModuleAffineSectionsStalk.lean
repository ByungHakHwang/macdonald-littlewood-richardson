import QtSelection.Geometry.Canonical.TildeNativeStalk
import Mathlib.Algebra.Homology.Additive

/-!
# Native stalks as scalar extensions of affine sections
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

variable {R : CommRingCat.{u}} (x : PrimeSpectrum R)

local notation "XSpec" => Spec R
set_option quotPrecheck false in
local notation "StalkRing" => (Spec R).presheaf.stalk x
local notation "G" => moduleSpecΓFunctor (R := R)
local notation "F" => schemeModuleStalkFunctor (Spec R) x
local notation "E" => ModuleCat.extendScalars (algebraMap R StalkRing)

set_option backward.isDefEq.respectTransparency false in
/-- The actual stalk of a quasi-coherent module on an affine spectrum is
obtained by extending scalars from its affine sections. -/
def schemeModuleAffineSectionsStalkIso (M : (XSpec).Modules) [M.IsQuasicoherent] :
    (E).obj ((G).obj M) ≅ schemeModuleStalk M x :=
  (tildeNativeStalkEquiv ((G).obj M) x).toModuleIso ≪≫ (F).mapIso (asIso M.fromTildeΓ)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem schemeModuleAffineSectionsStalkIso_hom_tmul (M : (XSpec).Modules) [M.IsQuasicoherent]
    (r : StalkRing) (m : (G).obj M) :
    (schemeModuleAffineSectionsStalkIso x M).hom (r ⊗ₜ[R] m) =
      r • schemeModuleStalkGerm M x ⊤ trivial m := by
  let A := (G).obj M
  let m₀ := tilde.toOpen A ⊤ m
  change schemeModuleStalkMap x M.fromTildeΓ (tildeNativeStalkEquiv A x (r ⊗ₜ[R] m)) = _
  rw [tildeNativeStalkEquiv_tmul, map_smul]
  have hg := schemeModuleStalkMap_germ x M.fromTildeΓ ⊤ trivial m₀
  have hm : M.fromTildeΓ.app ⊤ m₀ = m := by
    let F₀ := (modulesSpecToSheaf (R := R)).obj M
    have he := M.toOpen_fromTildeΓ_app (⊤ : (XSpec).Opens)
    change _ = F₀.obj.map (homOfLE (le_top : (⊤ : (XSpec).Opens) ≤ ⊤)).op at he
    rw [Subsingleton.elim (homOfLE (le_top : (⊤ : (XSpec).Opens) ≤ ⊤)).op (𝟙 (op ⊤)),
      F₀.obj.map_id] at he
    exact congrArg (fun g ↦ g m) he
  exact congrArg (r • ·) (hg.trans (congrArg (schemeModuleStalkGerm M x ⊤ trivial) hm))

set_option backward.isDefEq.respectTransparency false in
/-- Scalar extension of affine sections communicates with the native stalk map. -/
@[reassoc]
theorem schemeModuleAffineSectionsStalkIso_naturality {M N : (XSpec).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (g : M ⟶ N) :
    (E).map ((G).map g) ≫ (schemeModuleAffineSectionsStalkIso x N).hom =
      (schemeModuleAffineSectionsStalkIso x M).hom ≫ schemeModuleStalkMap x g := by
  apply ModuleCat.hom_ext
  let _ : Module R (schemeModuleStalk N x) := Module.compHom _ (algebraMap R StalkRing)
  let _ : IsScalarTower R StalkRing (schemeModuleStalk N x) := IsScalarTower.of_compHom R StalkRing _
  apply TensorProduct.AlgebraTensorModule.ext (R := R) (A := StalkRing)
    (M := StalkRing) (N := (G).obj M) (P := schemeModuleStalk N x)
  intro r m
  change (schemeModuleAffineSectionsStalkIso x N).hom (r ⊗ₜ[R] ((G).map g) m) =
    schemeModuleStalkMap x g ((schemeModuleAffineSectionsStalkIso x M).hom (r ⊗ₜ[R] m))
  rw [schemeModuleAffineSectionsStalkIso_hom_tmul, schemeModuleAffineSectionsStalkIso_hom_tmul, map_smul]
  have hh : ((G).map g) m = g.app ⊤ m := rfl
  rw [hh]
  exact congrArg (fun z : schemeModuleStalk N x ↦ r • z)
    (schemeModuleStalkMap_germ (X := XSpec) x g ⊤ trivial m).symm

end QtSelection.Geometry.Canonical
