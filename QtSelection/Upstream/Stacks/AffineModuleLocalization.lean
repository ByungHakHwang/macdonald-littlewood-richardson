/-
Adapted from AxiomMath/Stacks at commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Upstream path: StacksFrontier/AlgebraicGeometry/Modules/QuasicoherentBaseChange.lean.
Released under the upstream Apache-2.0 license. See QtSelection/Upstream/Stacks/NOTICE.md.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Localization of quasi-coherent modules on basic opens

Over a basic open inside an affine open, restriction realizes the localization
of the module of sections at the defining element.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace Stacks.AlgebraicGeometry.QuasicoherentBaseChange

variable {X : Scheme.{u}}

/-- The `Γ(X, V)`-algebra structure on `Γ(X, U)` for `U ≤ V`. -/
@[instance_reducible]
noncomputable def algebraOfLE (X : Scheme.{u}) {U V : X.Opens} (h : U ≤ V) :
    Algebra Γ(X, V) Γ(X, U) :=
  (X.presheaf.map (homOfLE h).op).hom.toAlgebra

/-- The `Γ(X, V)`-module structure on `Γ(M, U)` for `U ≤ V`. -/
@[instance_reducible]
noncomputable def moduleOfLE (M : X.Modules) {U V : X.Opens} (h : U ≤ V) :
    Module Γ(X, V) Γ(M, U) :=
  Module.compHom _ (X.presheaf.map (homOfLE h).op).hom

/-- Restriction of sections, as a `Γ(X, V)`-linear map. -/
noncomputable def restrictₗ (M : X.Modules) {U V : X.Opens} (h : U ≤ V) :
    letI := moduleOfLE M h
    Γ(M, V) →ₗ[Γ(X, V)] Γ(M, U) :=
  letI := moduleOfLE M h
  { toFun := M.presheaf.map (homOfLE h).op
    map_add' := map_add _
    map_smul' := fun r x ↦ M.map_smul (homOfLE h) r x }

/-- Restriction of sections over an affine scheme, as a linear map over the base ring. -/
noncomputable def specRestrictₗ {R : CommRingCat.{u}} (M : (Spec R).Modules)
    {U V : (Spec R).Opens} (h : U ≤ V) : Γ(M, V) →ₗ[R] Γ(M, U) where
  toFun := M.presheaf.map (homOfLE h).op
  map_add' := map_add _
  map_smul' r x := M.map_smul_Spec (homOfLE h).op r x

/-- On `Spec R`, the sections of a quasi-coherent module over a basic open are the localization
of its global sections. -/
theorem specIsLocalizedModule {R : CommRingCat.{u}} (M : (Spec R).Modules) [M.IsQuasicoherent]
    (a : R) {W : (Spec R).Opens} (hW : W = PrimeSpectrum.basicOpen a) :
    IsLocalizedModule.Away a (specRestrictₗ M (le_top (a := W))) := by
  subst hW
  exact (isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance a

/-- The image under `IsAffineOpen.fromSpec` of an open of `Spec Γ(X, U)` lands in `U`. -/
theorem fromSpec_image_le {U : X.Opens} (hU : IsAffineOpen U) (W : (Spec Γ(X, U)).Opens) :
    hU.fromSpec ''ᵁ W ≤ U :=
  (hU.fromSpec.image_le_opensRange W).trans hU.opensRange_fromSpec.le

/-- The `Γ(X, U)`-action on the sections of the restriction of `M` to `Spec Γ(X, U)` is the
one obtained by restricting sections of `𝒪_X` from `U`. -/
theorem smul_restrict (M : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    (W : (Spec Γ(X, U)).Opens) (r : Γ(X, U)) (x : Γ((M.restrict hU.fromSpec), W)) :
    (Scheme.Modules.restrictAppIso hU.fromSpec M W).hom (r • x) =
      (X.presheaf.map (homOfLE (fromSpec_image_le hU W)).op r) •
        ((Scheme.Modules.restrictAppIso hU.fromSpec M W).hom x) := by
  rw [Scheme.Modules.smul_Spec_def, Scheme.Modules.smul_restrictAppIso_hom_apply]
  congr 1
  have h : X.presheaf.map (homOfLE (fromSpec_image_le hU W)).op ≫ (hU.fromSpec.appIso W).hom =
      (Scheme.ΓSpecIso Γ(X, U)).inv ≫ (Spec Γ(X, U)).presheaf.map W.leTop.op := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.appLE, hU.fromSpec_app_self,
      Category.assoc, ← Functor.map_comp]
    rfl
  rw [← Iso.eq_comp_inv] at h
  exact congr($(h.symm).hom r)

/-- Sections of the restriction of `M` to `Spec Γ(X, U)` are the sections of `M` on the image. -/
noncomputable def restrictSectionsEquiv (M : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    (W : (Spec Γ(X, U)).Opens) :
    letI := moduleOfLE M (fromSpec_image_le hU W)
    Γ((M.restrict hU.fromSpec), W) ≃ₗ[Γ(X, U)] Γ(M, hU.fromSpec ''ᵁ W) :=
  letI := moduleOfLE M (fromSpec_image_le hU W)
  { toFun := (Scheme.Modules.restrictAppIso hU.fromSpec M W).hom
    invFun := (Scheme.Modules.restrictAppIso hU.fromSpec M W).inv
    map_add' := map_add _
    map_smul' := smul_restrict M hU W
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- Transport of sections along an equality of opens. -/
noncomputable def sectionsCongr (M : X.Modules) {U V V' : X.Opens} (hVV' : V = V')
    (hV : V ≤ U) (hV' : V' ≤ U) :
    letI := moduleOfLE M hV
    letI := moduleOfLE M hV'
    Γ(M, V) ≃ₗ[Γ(X, U)] Γ(M, V') :=
  letI := moduleOfLE M hV
  letI := moduleOfLE M hV'
  { toFun := M.presheaf.map (eqToHom hVV'.symm).op
    invFun := M.presheaf.map (eqToHom hVV').op
    map_add' := map_add _
    map_smul' := fun r x ↦ by
      have hring : (X.presheaf.map (eqToHom hVV'.symm).op) ((X.presheaf.map (homOfLE hV).op) r)
          = (X.presheaf.map (homOfLE hV').op) r := by
        rw [← Functor.map_comp_apply]; rfl
      refine (M.map_smul (eqToHom hVV'.symm) (X.presheaf.map (homOfLE hV).op r) x).trans ?_
      rw [hring]
      rfl
    left_inv := fun _ ↦ by
      rw [← Functor.map_comp_apply,
        show (eqToHom hVV'.symm).op ≫ (eqToHom hVV').op = 𝟙 _ from rfl, M.presheaf.map_id]
      rfl
    right_inv := fun _ ↦ by
      rw [← Functor.map_comp_apply,
        show (eqToHom hVV').op ≫ (eqToHom hVV'.symm).op = 𝟙 _ from rfl, M.presheaf.map_id]
      rfl }

/-- Transport of sections along an equality identifying an open with the ambient affine open. -/
noncomputable def sectionsCongrSelf (M : X.Modules) {U V : X.Opens} (hVU' : V = U)
    (hVU : V ≤ U) :
    letI := moduleOfLE M hVU
    Γ(M, V) ≃ₗ[Γ(X, U)] Γ(M, U) :=
  letI := moduleOfLE M hVU
  { toFun := M.presheaf.map (eqToHom hVU'.symm).op
    invFun := M.presheaf.map (eqToHom hVU').op
    map_add' := map_add _
    map_smul' := fun r x ↦ by
      refine (M.map_smul (eqToHom hVU'.symm) (X.presheaf.map (homOfLE hVU).op r) x).trans ?_
      congr 1
      rw [← Functor.map_comp_apply,
        show (homOfLE hVU).op ≫ (eqToHom hVU'.symm).op = 𝟙 _ from rfl, X.presheaf.map_id]
      rfl
    left_inv := fun _ ↦ by
      rw [← Functor.map_comp_apply,
        show (eqToHom hVU'.symm).op ≫ (eqToHom hVU').op = 𝟙 _ from rfl, M.presheaf.map_id]
      rfl
    right_inv := fun _ ↦ by
      rw [← Functor.map_comp_apply,
        show (eqToHom hVU').op ≫ (eqToHom hVU'.symm).op = 𝟙 _ from rfl, M.presheaf.map_id]
      rfl }

/-- Applying two restriction maps of sections of a module in a row is a single restriction map. -/
private theorem map_map_apply (M : X.Modules) {U V W : X.Opens} (f : op V ⟶ op U)
    (g : op W ⟶ op V) (k : op W ⟶ op U) (x : Γ(M, W)) :
    M.presheaf.map f (M.presheaf.map g x) = M.presheaf.map k x := by
  rw [← Functor.map_comp_apply]
  rfl

/-- Sections of a quasi-coherent module over a basic open of an affine open are the localization
of its sections over that affine open. -/
theorem isLocalizedModule_restrictₗ (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) (a : Γ(X, U)) {V : X.Opens} (hV : V = X.basicOpen a) (hVU : V ≤ U) :
    letI := moduleOfLE M hVU
    IsLocalizedModule.Away a (restrictₗ M hVU) := by
  let := moduleOfLE M hVU
  have hWb : (hU.fromSpec ⁻¹ᵁ X.basicOpen a) = PrimeSpectrum.basicOpen a :=
    hU.fromSpec_preimage_basicOpen a
  have hWimg : hU.fromSpec ''ᵁ (hU.fromSpec ⁻¹ᵁ X.basicOpen a) = V := by
    rw [hWb, hU.fromSpec_image_basicOpen, hV]
  have hTop : hU.fromSpec ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U :=
    (Scheme.Hom.image_top_eq_opensRange _).trans hU.opensRange_fromSpec
  set ι₁ := (restrictSectionsEquiv M hU ⊤).trans
    (sectionsCongrSelf M hTop (fromSpec_image_le hU ⊤)) with hι₁
  set ι₂ := (restrictSectionsEquiv M hU (hU.fromSpec ⁻¹ᵁ X.basicOpen a)).trans
    (sectionsCongr M hWimg (fromSpec_image_le hU _) hVU) with hι₂
  have hψ : IsLocalizedModule.Away a
      (specRestrictₗ (M.restrict hU.fromSpec)
        (le_top (a := hU.fromSpec ⁻¹ᵁ X.basicOpen a))) :=
    specIsLocalizedModule _ a hWb
  have h1 : IsLocalizedModule.Away a (ι₂.toLinearMap ∘ₗ
      specRestrictₗ (M.restrict hU.fromSpec)
        (le_top (a := hU.fromSpec ⁻¹ᵁ X.basicOpen a))) :=
    have := hψ
    IsLocalizedModule.of_linearEquiv (Submonoid.powers a) _ ι₂
  have heq : ι₂.toLinearMap ∘ₗ
      specRestrictₗ (M.restrict hU.fromSpec)
        (le_top (a := hU.fromSpec ⁻¹ᵁ X.basicOpen a)) =
      restrictₗ M hVU ∘ₗ ι₁.toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨y, rfl⟩ : ∃ y : Γ(M, hU.fromSpec ''ᵁ (⊤ : (Spec Γ(X, U)).Opens)), y = x := ⟨x, rfl⟩
    exact (map_map_apply M _ _ (homOfLE (hVU.trans hTop.ge)).op y).trans
      (map_map_apply M _ _ _ y).symm
  rw [heq] at h1
  exact (IsLocalizedModule.comp_iff_of_bijective_right (Submonoid.powers a)
    ι₁.toLinearMap ι₁.bijective).mp h1

end Stacks.AlgebraicGeometry.QuasicoherentBaseChange
