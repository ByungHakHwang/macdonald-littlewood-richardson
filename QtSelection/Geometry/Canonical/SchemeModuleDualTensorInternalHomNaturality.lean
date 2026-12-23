import QtSelection.Geometry.Canonical.SchemeModuleDualTensorInternalHom
import QtSelection.Geometry.Canonical.SchemeModuleStalkExtTargetNaturality
import QtSelection.Geometry.Canonical.SchemeModuleTwistedDualPullbackAction

/-!
# Naturality of the internal Hom comparison for twisted duals
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

private theorem schemeModuleTensorMap_id_eq_leftMap {Z : Scheme.{u}} {M M' : Z.Modules} (f : M ⟶ M') (L : Z.Modules) :
    schemeModuleTensorMap f (𝟙 L) = schemeModuleTensorLeftMap f L := by
  let F : Z.Modules ⥤ PresheafOfModulesOfCommRing Z.presheaf := SheafOfModules.forget Z.ringCatSheaf
  have h : F.map f ⊗ₘ F.map (𝟙 L) = F.map f ▷ F.obj L := by
    rw [F.map_id L, MonoidalCategory.tensorHom_id]
  exact congrArg (PresheafOfModules.sheafification (𝟙 Z.ringCatSheaf.obj)).map h

/-- The twisted-dual comparison preserves precomposition and changes its coefficient line by postcomposition. -/
theorem schemeModuleTwistedDualInternalHomIso_precomp {Z : Scheme.{u}} (M : Z.Modules) [M.IsQuasicoherent]
    {L L' : Z.Modules} (e : L ≅ L')
    (hProj : ∀ U : Z.affineOpens, Module.Finite Γ(Z, U.1) Γ(M, U.1) ∧
      Module.Projective Γ(Z, U.1) Γ(M, U.1)) (a : M ⟶ M) :
    let d := schemeModuleDualTensorInternalHomIso M L hProj ≪≫ (schemeModuleInternalHomTargetFunctor M).mapIso e
    schemeModuleTwistedDualPrecomp L a ≫ d.hom = d.hom ≫ schemeModuleInternalHomPrecomp (N := L') a := by
  let d := schemeModuleDualTensorInternalHomMap M L
  let t := schemeModuleInternalHomPostcomp (M := M) e.hom
  have h := schemeModuleDualTensorInternalHomMap_precomp M L a
  have h' := schemeModuleInternalHomPostcomp_precomp a e.hom
  change schemeModuleTensorMap (schemeModuleInternalHomPrecomp a) (𝟙 L) ≫ (d ≫ t) =
      (d ≫ t) ≫ schemeModuleInternalHomPrecomp (N := L') a
  rw [schemeModuleTensorMap_id_eq_leftMap (Z := Z) (schemeModuleInternalHomPrecomp a) L]
  exact ((CommSq.mk h).vert_comp (CommSq.mk h'.symm)).w

/-- The twisted-dual comparison together with its precomposition square for
every endomorphism of the source. -/
def schemeModuleTwistedDualInternalHomComparison {Z : Scheme.{u}} (M : Z.Modules) [M.IsQuasicoherent]
    {L L' : Z.Modules} (e : L ≅ L')
    (hProj : ∀ U : Z.affineOpens, Module.Finite Γ(Z, U.1) Γ(M, U.1) ∧
      Module.Projective Γ(Z, U.1) Γ(M, U.1)) :
    {d : schemeModuleTensor (schemeModuleInternalHom M (SheafOfModules.unit Z.ringCatSheaf)) L ≅
        schemeModuleInternalHom M L' //
      ∀ a : M ⟶ M, schemeModuleTwistedDualPrecomp L a ≫ d.hom =
        d.hom ≫ schemeModuleInternalHomPrecomp (N := L') a} :=
  ⟨schemeModuleDualTensorInternalHomIso M L hProj ≪≫ (schemeModuleInternalHomTargetFunctor M).mapIso e,
    schemeModuleTwistedDualInternalHomIso_precomp (Z := Z) M e hProj⟩

end QtSelection.Geometry.Canonical
