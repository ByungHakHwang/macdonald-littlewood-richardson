import QtSelection.Geometry.Canonical.SchemeModuleNativeStalkOpenRestriction
import QtSelection.Geometry.Canonical.TildeInternalHomNativeStalk
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Transport of the internal Hom stalk comparison through local frames
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

variable {X : Scheme.{u}}

/-- Postcomposition in the second variable of a scheme module internal Hom. -/
def schemeModuleInternalHomPostcomp {M N P : X.Modules} (ψ : N ⟶ P) :
    schemeModuleInternalHom M N ⟶ schemeModuleInternalHom M P :=
  ⟨PresheafOfModules.ihomMap (R := X.presheaf) M.val ψ.val⟩

set_option backward.isDefEq.respectTransparency false in
/-- The covariant internal-Hom functor with a fixed source sheaf. -/
def schemeModuleInternalHomTargetFunctor (M : X.Modules) : X.Modules ⥤ X.Modules where
  obj N := schemeModuleInternalHom M N
  map ψ := schemeModuleInternalHomPostcomp ψ
  map_id N := by
    apply SheafOfModules.hom_ext
    exact (PresheafOfModules.ihomFunctor (R := X.presheaf) M.val).map_id N.val
  map_comp ψ θ := by
    apply SheafOfModules.hom_ext
    exact (PresheafOfModules.ihomFunctor (R := X.presheaf) M.val).map_comp ψ.val θ.val

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation on native stalks sends postcomposition to the literal
stalk map of the target morphism. -/
theorem schemeModuleInternalHomStalkEval_postcomp {M N P : X.Modules} (ψ : N ⟶ P) (x : X)
    (f : schemeModuleStalk (schemeModuleInternalHom M N) x) :
    schemeModuleInternalHomStalkEval M P x
        (schemeModuleStalkMap x (schemeModuleInternalHomPostcomp (M := M) ψ) f) =
      (schemeModuleStalkMap x ψ).hom.comp (schemeModuleInternalHomStalkEval M N x f) := by
  let H := schemeModuleInternalHom M N
  let θ := schemeModuleInternalHomPostcomp (M := M) ψ
  apply LinearMap.ext
  intro m
  obtain ⟨U, hxU, s, hs⟩ := H.presheaf.exists_germ_eq f
  obtain ⟨V, hVU, hxV, mV, hm⟩ := M.presheaf.exists_le_germ_eq m hxU
  let sV := H.presheaf.map (homOfLE hVU).op s
  have hf : schemeModuleStalkGerm H x V hxV sV = f :=
    (H.presheaf.germ_res_apply (homOfLE hVU) x hxV s).trans hs
  have hm' : schemeModuleStalkGerm M x V hxV mV = m := hm
  rw [← hf, ← hm', LinearMap.comp_apply]
  have hMap : schemeModuleStalkMap x θ (schemeModuleStalkGerm H x V hxV sV) =
      schemeModuleStalkGerm (schemeModuleInternalHom M P) x V hxV (θ.app V sV) :=
    schemeModuleStalkMap_germ x θ V hxV sV
  rw [hMap, schemeModuleInternalHomStalkEval_germ, schemeModuleInternalHomStalkEval_germ]
  exact (schemeModuleStalkMap_germ x ψ V hxV _).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- Bijectivity of the canonical stalk evaluation is preserved by
isomorphisms of the source and of the target sheaves. -/
theorem schemeModuleInternalHomStalkEval_bijective_of_iso
    {M N M' N' : X.Modules} (eM : M ≅ M') (eN : N ≅ N') (x : X)
    (h : Function.Bijective (schemeModuleInternalHomStalkEval M' N' x)) :
    Function.Bijective (schemeModuleInternalHomStalkEval M N x) := by
  let F := schemeModuleStalkFunctor X x
  let eH := (schemeModuleInternalHomFunctor N).mapIso eM.symm.op ≪≫
    (schemeModuleInternalHomTargetFunctor M').mapIso eN
  let hStalk := (F.mapIso eH).toLinearEquiv
  let R := X.presheaf.stalk x
  let homStalk :
      (schemeModuleStalk M x →ₗ[R] schemeModuleStalk N x) ≃ₗ[R]
        (schemeModuleStalk M' x →ₗ[R] schemeModuleStalk N' x) :=
    LinearEquiv.arrowCongr (F.mapIso eM).toLinearEquiv (F.mapIso eN).toLinearEquiv
  have hEval (f : schemeModuleStalk (schemeModuleInternalHom M N) x) :
      schemeModuleInternalHomStalkEval M' N' x (hStalk f) =
        homStalk (schemeModuleInternalHomStalkEval M N x f) := by
    have he : eH.hom = schemeModuleInternalHomPrecomp eM.inv ≫
        schemeModuleInternalHomPostcomp eN.hom := rfl
    have hMap : hStalk f = schemeModuleStalkMap x (schemeModuleInternalHomPostcomp eN.hom)
        (schemeModuleStalkMap x (schemeModuleInternalHomPrecomp eM.inv) f) := by
      change (F.map eH.hom) f = _
      rw [he, F.map_comp]
      rfl
    rw [hMap, schemeModuleInternalHomStalkEval_postcomp, schemeModuleInternalHomStalkEval_precomp]
    rfl
  have hFun : (schemeModuleInternalHomStalkEval M N x : _ → _) =
      homStalk.symm ∘ schemeModuleInternalHomStalkEval M' N' x ∘ hStalk := by
    funext f
    exact (homStalk.symm_apply_apply _).symm.trans (congrArg homStalk.symm (hEval f).symm)
  rw [hFun]
  exact homStalk.symm.bijective.comp (h.comp hStalk.bijective)

set_option backward.isDefEq.respectTransparency false in
/-- Affine finite-free coordinates on an open neighborhood suffice to
identify the canonical internal Hom stalk with ordinary module Hom. -/
theorem schemeModuleInternalHomStalkEval_bijective_of_affineFree
    {R : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j]
    {M N : X.Modules} (M₀ N₀ : ModuleCat.{u} R) [Module.Free R M₀] [Module.Finite R M₀]
    (eM : M.restrict j ≅ tilde M₀) (eN : N.restrict j ≅ tilde N₀) (x : Spec R) :
    Function.Bijective (schemeModuleInternalHomStalkEval M N (j x)) :=
  schemeModuleInternalHomStalkEval_bijective_of_restrict j M N x
    (schemeModuleInternalHomStalkEval_bijective_of_iso eM eN x (by
      have h (f) := tildeInternalHomNativeStalkEquiv_apply M₀ N₀ x f
      exact (funext h : (tildeInternalHomNativeStalkEquiv M₀ N₀ x : _ → _) = _ ) ▸
        (tildeInternalHomNativeStalkEquiv M₀ N₀ x).bijective))

set_option backward.isDefEq.respectTransparency false in
/-- A free affine presentation in an open neighborhood gives a projective
literal stalk over the ambient structure ring. -/
theorem schemeModuleStalkProjective_of_affineFree
    {R : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j]
    {M : X.Modules} (M₀ : ModuleCat.{u} R) [Module.Free R M₀]
    (eM : M.restrict j ≅ tilde M₀) (x : Spec R) :
    Projective (schemeModuleStalk M (j x)) := by
  let b := Module.Free.chooseBasis R M₀
  let c := (b.baseChange ((Spec R).presheaf.stalk x)).map (tildeNativeStalkEquiv M₀ x)
  let d := c.map (((schemeModuleStalkFunctor (Spec R) x).mapIso eM).toLinearEquiv.symm)
  exact ModuleCat.projective_of_free (schemeModuleRestrictStalkBasis j M x d)

set_option backward.isDefEq.respectTransparency false in
/-- An affine trivialization of a line gives a literal ambient stalk frame. -/
def schemeModuleStalkLineEquiv_of_affineTrivial
    {R : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j]
    {N : X.Modules} (eN : N.restrict j ≅ tilde (ModuleCat.of R R)) (x : Spec R) :
    schemeModuleStalk N (j x) ≃ₗ[X.presheaf.stalk (j x)] X.presheaf.stalk (j x) := by
  let S := (Spec R).presheaf.stalk x
  let e := ((schemeModuleStalkFunctor (Spec R) x).mapIso eN).toLinearEquiv
  let t := (tildeNativeStalkEquiv (ModuleCat.of R R) x).symm
  exact schemeModuleRestrictStalkLineEquiv j N x (e.trans
    (t.trans (TensorProduct.AlgebraTensorModule.rid R S S)))

end QtSelection.Geometry.Canonical
