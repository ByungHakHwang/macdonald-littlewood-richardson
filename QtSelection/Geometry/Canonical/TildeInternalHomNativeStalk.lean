import QtSelection.Geometry.Canonical.SchemeModuleDualHomStalk
import QtSelection.Geometry.Canonical.TildeInternalHom
import QtSelection.Geometry.Canonical.TildeNativeStalk
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# The internal Hom stalk of an associated finite free module
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- If the affine source module is finite free, the actual germ evaluation
map is a linear equivalence with maps of the literal stalk modules. -/
def tildeInternalHomNativeStalkEquiv {R : CommRingCat.{u}} (M N : ModuleCat.{u} R)
    [Module.Free R M] [Module.Finite R M] (x : PrimeSpectrum R) :
    schemeModuleStalk (schemeModuleInternalHom (tilde M) (tilde N)) x ≃ₗ[(Spec R).presheaf.stalk x]
      (schemeModuleStalk (tilde M) x →ₗ[(Spec R).presheaf.stalk x] schemeModuleStalk (tilde N) x) := by
  let _ : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  let S := (Spec R).presheaf.stalk x
  let H := ModuleCat.of R (M →ₗ[R] N)
  let I := schemeModuleInternalHom (tilde M) (tilde N)
  let iso := tildeInternalHomIso M N
  let isoₓ := (schemeModuleStalkFunctor (Spec R) x).mapIso iso
  let eH := tildeNativeStalkEquiv H x
  let m : M →ₗ[R] schemeModuleStalk (tilde M) x := (tilde.toStalk M x).hom
  let n : N →ₗ[R] schemeModuleStalk (tilde N) x := (tilde.toStalk N x).hom
  have bm : IsBaseChange S m := tildeNativeStalk_isBaseChange M x
  have bn : IsBaseChange S n := tildeNativeStalk_isBaseChange N x
  let b := bm.linearMapLeftRight bn
  let v := eH.trans isoₓ.symm.toLinearEquiv
  let ev := schemeModuleInternalHomStalkEval (tilde M) (tilde N) x
  have h : ev.comp v.toLinearMap = b.equiv.toLinearMap := by
    apply (TensorProduct.isBaseChange R (M →ₗ[R] N) S).algHom_ext
    intro f
    apply bm.algHom_ext
    intro z
    change ev (schemeModuleStalkMap x iso.inv (eH ((1 : S) ⊗ₜ[R] f))) (m z) =
      b.equiv ((1 : S) ⊗ₜ[R] f) (m z)
    have hH : eH ((1 : S) ⊗ₜ[R] f) = schemeModuleStalkGerm (tilde H) x ⊤ trivial (tilde.toOpen H ⊤ f) := by
      rw [tildeNativeStalkEquiv_tmul, one_smul]
    have hI : schemeModuleStalkMap x iso.inv (schemeModuleStalkGerm (tilde H) x ⊤ trivial (tilde.toOpen H ⊤ f)) =
        schemeModuleStalkGerm I x ⊤ trivial (iso.inv.app ⊤ (tilde.toOpen H ⊤ f)) :=
      (schemeModuleStalkMap_germ x iso.inv ⊤ trivial (tilde.toOpen H ⊤ f) :)
    have hM : m z = schemeModuleStalkGerm (tilde M) x ⊤ trivial (tilde.toOpen M ⊤ z) := rfl
    have hB : b.equiv ((1 : S) ⊗ₜ[R] f) (m z) = n (f z) := by
      rw [b.equiv_tmul, one_smul, IsBaseChange.linearMapLeftRightHom_comp_apply]
    rw [hB, hH, hI, hM, schemeModuleInternalHomStalkEval_germ]
    exact congrArg (schemeModuleStalkGerm (tilde N) x ⊤ trivial)
      (tildeInternalHomIso_inv_toOpen_eval M N ⊤ f z)
  have he : ev = (v.symm.trans b.equiv).toLinearMap := by
    apply LinearMap.ext
    intro s
    obtain ⟨r, rfl⟩ := v.surjective s
    exact (LinearMap.congr_fun h r).trans (congrArg b.equiv (v.symm_apply_apply r).symm)
  exact LinearEquiv.ofBijective ev (he.symm ▸ (v.symm.trans b.equiv).bijective)

@[simp] theorem tildeInternalHomNativeStalkEquiv_apply {R : CommRingCat.{u}} (M N : ModuleCat.{u} R)
    [Module.Free R M] [Module.Finite R M] (x : PrimeSpectrum R)
    (f : schemeModuleStalk (schemeModuleInternalHom (tilde M) (tilde N)) x) :
    tildeInternalHomNativeStalkEquiv M N x f = schemeModuleInternalHomStalkEval (tilde M) (tilde N) x f := rfl

end QtSelection.Geometry.Canonical
