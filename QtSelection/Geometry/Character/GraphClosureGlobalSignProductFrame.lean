import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenPullbackUnit
import QtSelection.Geometry.Canonical.SchemeModulePullbackSectionRestriction

/-!
# Affine frames of pulled-back sign lines

Extension of scalars carries an affine generator to the actual pullback of
that generator. The source affine open may be any affine open contained in
the inverse image of the original chart.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

private theorem baseChangeFrame_bijective {R S A B : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [Module S B] [IsScalarTower R S B] (u : A →ₗ[R] B) (hu : IsBaseChange S u)
    (e : R ≃ₗ[R] A) : Function.Bijective (fun s : S ↦ s • u (e 1)) := by
  let E := (Algebra.TensorProduct.rid R S S).symm.toLinearEquiv.trans
    ((e.baseChange R S R A).trans hu.equiv)
  have h : (fun s : S ↦ s • u (e 1)) = (E : S → B) := by
    funext s
    change _ = hu.equiv ((e.baseChange R S R A) ((Algebra.TensorProduct.rid R S S).symm s))
    rw [Algebra.TensorProduct.rid_symm_apply, LinearEquiv.baseChange_tmul, IsBaseChange.equiv_tmul]
  rw [h]
  exact E.bijective

private def sectionFrameMap {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (m : Γ(M, U)) :
    Γ(X, U) →ₗ[Γ(X, U)] Γ(M, U) := LinearMap.id.smulRight m

private theorem sectionFrame_equalOpen {X : Scheme.{u}} (M : X.Modules)
    {U V : X.Opens} (h : V = U) (m : Γ(M, U))
    (hm : Function.Bijective (sectionFrameMap M U m)) :
    Function.Bijective (sectionFrameMap M V (M.val.map (eqToHom h).op m)) := by
  subst V
  have he : M.val.map (eqToHom (rfl : U = U)).op m = m := by
    rw [eqToHom_refl, op_id, PresheafOfModules.map_id]
    rfl
  simpa only [he] using hm

private theorem sectionFrame_iso {X : Scheme.{u}} {M N : X.Modules}
    (e : M ≅ N) (U : X.Opens) (m : Γ(M, U))
    (hm : Function.Bijective (sectionFrameMap M U m)) :
    Function.Bijective (sectionFrameMap N U (e.hom.app U m)) := by
  let E := (SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso e
  change Function.Bijective (fun r : Γ(X, U) ↦ r • e.hom.app U m)
  have h : (fun r : Γ(X, U) ↦ r • e.hom.app U m) = (fun r : Γ(X, U) ↦ E.hom (r • m)) :=
    funext fun r ↦ (e.hom.app_smul r m).symm
  rw [h]
  exact E.toLinearEquiv.bijective.comp hm

private theorem schemeModulePullbackFrameOnLE_bijective {X Y : Scheme.{u}}
    (f : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ f ⁻¹ᵁ U) (e : Γ(X, U) ≃ₗ[Γ(X, U)] Γ(M, U)) :
    Function.Bijective (sectionFrameMap ((Scheme.Modules.pullback f).obj M) V
      (schemeModulePullbackSectionOnLE f M h (e 1))) := by
  let _ : IsAffine V.toScheme := hV
  let j := V.ι
  let g := j ≫ f
  let W := g ⁻¹ᵁ U
  let P := (Scheme.Modules.pullback g).obj M
  let Q := (Scheme.Modules.pullback f).obj M
  have hW : W = ⊤ := top_unique (by
    change ⊤ ≤ (V.ι ≫ f) ⁻¹ᵁ U
    rw [Scheme.Hom.comp_preimage, ← V.ι_preimage_self]
    exact j.preimage_mono h)
  have hWaff : IsAffineOpen W := hW.symm ▸ isAffineOpen_top V.toScheme
  let R : CommRingCat.{u} := Γ(X, U)
  let S : CommRingCat.{u} := Γ(V.toScheme, W)
  let S₁ : ModuleCat.{u} S := P.val.obj (op W)
  let k : R ⟶ S := g.app U
  let _ : Algebra R S := k.hom.toAlgebra
  let _ : Module R S₁ := Module.compHom S₁ k.hom
  let _ : IsScalarTower R S S₁ := IsScalarTower.of_compHom R S S₁
  let u : Γ(M, U) →ₗ[R] S₁ := (schemeModulePullbackSectionHom g M U).hom
  have hu : IsBaseChange S u := schemeModulePullbackSectionIsBaseChange_of_affineOpen g hU hWaff M
  have h₀ : Function.Bijective (sectionFrameMap P W (schemeModulePullbackSectionHom g M U (e 1))) :=
    baseChangeFrame_bijective u hu e
  let x := schemeModulePullbackSectionOnLE g M hW.ge (e 1)
  have h₁ : Function.Bijective (sectionFrameMap P ⊤ x) := by
    change Function.Bijective (sectionFrameMap P ⊤
      (P.val.map (homOfLE hW.ge).op (schemeModulePullbackSectionHom g M U (e 1))))
    rw [show (homOfLE hW.ge : ⊤ ⟶ W) = eqToHom hW.symm from Subsingleton.elim _ _]
    exact sectionFrame_equalOpen P hW.symm _ h₀
  let A := (Scheme.Modules.pullbackComp j f).symm.app M
  let B := (Scheme.Modules.restrictFunctorIsoPullback j).symm.app Q
  let V₀ := j ''ᵁ (⊤ : V.toScheme.Opens)
  have hV₀ : V₀ = V := V.ι_image_top
  let h₀V : V₀ ≤ f ⁻¹ᵁ U := hV₀.le.trans h
  let q := schemeModulePullbackSectionOnLE f M h₀V (e 1)
  let hTop : (⊤ : V.toScheme.Opens) ≤ j ⁻¹ᵁ V₀ := (j.preimage_image_eq ⊤).ge
  have hA : A.hom.app ⊤ x = schemeModulePullbackSectionOnLE j Q hTop q :=
    (schemeModulePullbackComp_inv_app_sectionOnLE j f M hW.ge (e 1)).trans
      (schemeModulePullbackSectionOnLE_restrict j Q h₀V hTop
        (schemeModulePullbackSectionHom f M U (e 1))).symm
  have hB : B.hom.app ⊤ (schemeModulePullbackSectionOnLE j Q hTop q) = q :=
    schemeModuleRestrictFunctorIsoPullback_inv_app_sectionOnLE j Q ⊤ q
  have h₂ := sectionFrame_iso B ⊤ (A.hom.app ⊤ x) (sectionFrame_iso A ⊤ x h₁)
  rw [hA, hB] at h₂
  let ρ : Γ(V.toScheme, ⊤) ⟶ Γ(Y, V₀) := (j.appIso ⊤).inv
  have hρ : Function.Bijective ρ := ConcreteCategory.bijective_of_isIso ρ
  have hr : (sectionFrameMap (Q.restrict j) ⊤ q : Γ(V.toScheme, ⊤) → Γ(Q.restrict j, ⊤)) =
      (sectionFrameMap Q V₀ q) ∘ ρ := rfl
  rw [hr] at h₂
  have h₃ := sectionFrame_equalOpen Q hV₀.symm q ((Function.Bijective.of_comp_iff _ hρ).mp h₂)
  have hq : Q.val.map (eqToHom hV₀.symm).op q = schemeModulePullbackSectionOnLE f M h (e 1) := by
    change Q.val.map (eqToHom hV₀.symm).op
      (Q.val.map (homOfLE h₀V).op (schemeModulePullbackSectionHom f M U (e 1))) =
      Q.val.map (homOfLE h).op (schemeModulePullbackSectionHom f M U (e 1))
    rw [← PresheafOfModules.map_comp_apply]
    exact Q.val.congr_map_apply (Subsingleton.elim _ _) _
  simpa only [hq] using h₃

/-- Pulling back an affine frame gives a frame on any affine open that maps into the original chart. -/
def schemeModulePullbackFrameOnLE {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    [M.IsQuasicoherent] {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ f ⁻¹ᵁ U) (e : Γ(X, U) ≃ₗ[Γ(X, U)] Γ(M, U)) :
    Γ(Y, V) ≃ₗ[Γ(Y, V)] Γ((Scheme.Modules.pullback f).obj M, V) :=
  LinearEquiv.ofBijective (sectionFrameMap ((Scheme.Modules.pullback f).obj M) V
    (schemeModulePullbackSectionOnLE f M h (e 1)))
    (schemeModulePullbackFrameOnLE_bijective f M hU hV h e)

@[simp]
theorem schemeModulePullbackFrameOnLE_one {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    [M.IsQuasicoherent] {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ f ⁻¹ᵁ U) (e : Γ(X, U) ≃ₗ[Γ(X, U)] Γ(M, U)) :
    schemeModulePullbackFrameOnLE f M hU hV h e 1 = schemeModulePullbackSectionOnLE f M h (e 1) :=
  one_smul _ _

end QtSelection.Geometry.Canonical
