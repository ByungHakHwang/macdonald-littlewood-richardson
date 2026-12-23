import QtSelection.Algebra.ExteriorPowerBaseChange
import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
import Mathlib.Algebra.Category.ModuleCat.Presheaf.OfCommRing

/-!
# Exterior powers of presheaves of modules
-/

noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

variable {R A : CommRingCat.{u}} (f : R ⟶ A) {M : ModuleCat.{u} R} {N : ModuleCat.{u} A}

set_option backward.isDefEq.respectTransparency false in
/-- Exterior powers of the semilinear restriction map, constructed by
extending scalars first. -/
def exteriorModuleRestrict (g : M ⟶ (ModuleCat.restrictScalars f.hom).obj N) (n : ℕ) :
    M.exteriorPower n ⟶ (ModuleCat.restrictScalars f.hom).obj (N.exteriorPower n) := by
  let _ : Algebra R A := f.hom.toAlgebra
  let _ : Module R N := Module.compHom N f.hom
  let _ : Module R (⋀[A]^n N) := Module.compHom _ f.hom
  let _ : IsScalarTower R A N := IsScalarTower.of_compHom R A N
  let _ : IsScalarTower R A (⋀[A]^n N) := IsScalarTower.of_compHom R A _
  let L : A ⊗[R] M →ₗ[A] N := LinearMap.liftBaseChange A g.hom
  let G := (exteriorPower.map n L).comp (QtSelection.Algebra.exteriorPowerBaseChange R A M n).toLinearMap
  let H : (⋀[R]^n M) →ₗ[R] (⋀[A]^n N) :=
    (G.restrictScalars R).comp (TensorProduct.mk R A (⋀[R]^n M) 1)
  exact ModuleCat.ofHom (X := M.exteriorPower n)
    (Y := (ModuleCat.restrictScalars f.hom).obj (N.exteriorPower n)) H

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem exteriorModuleRestrict_mk (g : M ⟶ (ModuleCat.restrictScalars f.hom).obj N)
    (n : ℕ) (v : Fin n → M) :
    exteriorModuleRestrict f g n (ModuleCat.exteriorPower.mk v) =
      (ModuleCat.exteriorPower.mk (M := N) (fun i ↦ g (v i)) : N.exteriorPower n) := by
  let _ : Algebra R A := f.hom.toAlgebra
  let _ : Module R N := Module.compHom N f.hom
  let _ : IsScalarTower R A N := IsScalarTower.of_compHom R A N
  let l : M →ₗ[R] N := g.hom
  change exteriorPower.map n (LinearMap.liftBaseChange A l)
    (QtSelection.Algebra.exteriorPowerBaseChange R A M n (1 ⊗ₜ[R] exteriorPower.ιMulti R n v)) = _
  simp [exteriorPower.map_apply_ιMulti, Function.comp_def, l]
  rfl

section Presheaf

variable {C : Type u} [Category.{u} C] {B : Cᵒᵖ ⥤ CommRingCat.{u}}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The exterior power of a presheaf of modules, with semilinear
restrictions on all opens. -/
def exteriorPresheaf (F : PresheafOfModulesOfCommRing.{u} B) (n : ℕ) :
    PresheafOfModulesOfCommRing.{u} B :=
  PresheafOfModulesOfCommRing.mk (fun U ↦ (F.obj U).exteriorPower n)
    (fun i ↦ exteriorModuleRestrict (B.map i) (F.map i) n)
    (fun U ↦ by
      apply ModuleCat.hom_ext
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      change exteriorModuleRestrict (B.map (𝟙 U)) (F.map (𝟙 U)) n (ModuleCat.exteriorPower.mk v) =
        ModuleCat.exteriorPower.mk v
      rw [exteriorModuleRestrict_mk]
      congr 1
      funext i
      exact congrArg
        (fun a : F.obj U ⟶ (ModuleCat.restrictScalars (B.map (𝟙 U)).hom).obj (F.obj U) ↦ a (v i))
        (F.map_id U))
    (fun i j ↦ by
      apply ModuleCat.hom_ext
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro v
      change exteriorModuleRestrict (B.map (i ≫ j)) (F.map (i ≫ j)) n (ModuleCat.exteriorPower.mk v) =
        exteriorModuleRestrict (B.map j) (F.map j) n
          (exteriorModuleRestrict (B.map i) (F.map i) n (ModuleCat.exteriorPower.mk v))
      rw [exteriorModuleRestrict_mk, exteriorModuleRestrict_mk, exteriorModuleRestrict_mk]
      congr 1
      funext a
      exact F.map_comp_apply i j (v a))

end Presheaf

end QtSelection.Geometry.Canonical
