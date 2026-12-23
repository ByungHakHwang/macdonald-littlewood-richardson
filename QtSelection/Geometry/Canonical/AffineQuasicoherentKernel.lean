import QtSelection.Upstream.NYLL.SchemeTheory.Modules.Quasicoherent.QuasicoherentLocal

/-!
# Kernels of quasi-coherent modules

Evaluation on any open gives the linear kernel of the section map.
On affine spectra those kernels commute with principal localization.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.Modules

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

section Affine

variable {R : CommRingCat.{u}}

private def specSectionEvaluation (U : (Spec R).Opens) : (Spec R).Modules ⥤ ModuleCat.{u} R where
  obj Q := ModuleCat.of R Γ(Q, U)
  map f := ModuleCat.ofHom
    { toFun := f.app U
      map_add' := fun x y => (f.app U).hom.map_add x y
      map_smul' := fun r z => by
        simp only [Scheme.Modules.smul_Spec_def, Hom.app_smul, RingHom.id_apply] }
  map_id _ := rfl
  map_comp _ _ := rfl

private instance (U : (Spec R).Opens) : PreservesFiniteLimits (specSectionEvaluation U) := by
  let F := specSectionEvaluation U
  let G := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  let A := Scheme.Modules.toPresheaf (Spec R)
  let B := (CategoryTheory.evaluation (Spec R).Opensᵒᵖ AddCommGrpCat.{u}).obj (op U)
  let H := A ⋙ B
  let e : F ⋙ G ≅ H := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  have : PreservesFiniteLimits A := by dsimp only [A]; infer_instance
  have : PreservesFiniteLimits B := by dsimp only [B]; infer_instance
  have : PreservesFiniteLimits H := comp_preservesFiniteLimits A B
  have : PreservesFiniteLimits (F ⋙ G) := preservesFiniteLimits_of_natIso e.symm
  exact preservesFiniteLimits_of_reflects_of_preserves F G

private instance (U : (Spec R).Opens) : (specSectionEvaluation U).PreservesZeroMorphisms := by
  refine ⟨fun _ _ => ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

variable {M N : (Spec R).Modules} (g : M ⟶ N)

local notation "F" U => specSectionEvaluation (R := R) U

private def specKernelSectionEquiv (U : (Spec R).Opens) :
    (F U).obj (kernel g) ≃ₗ[R] ((F U).map g).hom.ker :=
  (PreservesKernel.iso (F U) g ≪≫ ModuleCat.kernelIsoKer ((F U).map g)).toLinearEquiv

private theorem specKernelSectionEquiv_coe (U : (Spec R).Opens)
    (z : (F U).obj (kernel g)) :
    (specKernelSectionEquiv g U z).val = (F U).map (kernel.ι g) z := by
  have e : (PreservesKernel.iso (F U) g ≪≫ ModuleCat.kernelIsoKer ((F U).map g)).hom ≫
      ModuleCat.ofHom (((F U).map g).hom.ker).subtype = (F U).map (kernel.ι g) := by
    simp
  exact congrArg (fun f : (F U).obj (kernel g) ⟶ (F U).obj M => f z) e

private def specBasicOpenModuleRestriction (Q : (Spec R).Modules) (r : R) :
    Γ(Q, ⊤) →ₗ[R] Γ(Q, PrimeSpectrum.basicOpen r) where
  toFun := Q.presheaf.map (PrimeSpectrum.basicOpen r).leTop.op
  map_add' := fun x y => (Q.presheaf.map (PrimeSpectrum.basicOpen r).leTop.op).hom.map_add x y
  map_smul' := Q.map_smul_Spec (PrimeSpectrum.basicOpen r).leTop.op

private theorem specBasicOpenModuleRestriction_naturality {Q Q' : (Spec R).Modules}
    (p : Q ⟶ Q') (r : R) (z : (F ⊤).obj Q) :
    (F (PrimeSpectrum.basicOpen r)).map p (specBasicOpenModuleRestriction Q r z) =
      specBasicOpenModuleRestriction Q' r ((F ⊤).map p z) :=
  congrArg (fun f : Γ(Q, ⊤) ⟶ Γ(Q', PrimeSpectrum.basicOpen r) => f z)
    (p.mapPresheaf.naturality (PrimeSpectrum.basicOpen r).leTop.op)

private theorem affineKernel_isQuasicoherent [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (kernel g).IsQuasicoherent := by
  rw [isQuasicoherent_iff_isIso_fromTildeΓ, isIso_fromTildeΓ_iff_isLocalizing]
  intro r
  let D := PrimeSpectrum.basicOpen r
  let p := specBasicOpenModuleRestriction M r
  let q := specBasicOpenModuleRestriction N r
  let k := specBasicOpenModuleRestriction (kernel g) r
  let a := ((F ⊤).map g).hom
  let b := ((F D).map g).hom
  have : IsLocalizedModule (.powers r) p :=
    (isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance r
  have : IsLocalizedModule (.powers r) q :=
    (isIso_fromTildeΓ_iff_isLocalizing N).mp inferInstance r
  let B := Localization.Away r
  let : Module B Γ(M, PrimeSpectrum.basicOpen r) := IsLocalizedModule.module (.powers r) p
  let : Module B Γ(N, PrimeSpectrum.basicOpen r) := IsLocalizedModule.module (.powers r) q
  have : IsScalarTower R B Γ(M, PrimeSpectrum.basicOpen r) := IsLocalizedModule.isScalarTower_module (.powers r) p
  have : IsScalarTower R B Γ(N, PrimeSpectrum.basicOpen r) := IsLocalizedModule.isScalarTower_module (.powers r) q
  have h : b = IsLocalizedModule.map (.powers r) p q a := by
    apply IsLocalizedModule.ext (.powers r) p (IsLocalizedModule.map_units q)
    rw [IsLocalizedModule.map_comp]
    ext z
    exact specBasicOpenModuleRestriction_naturality g r z
  let L := LinearMap.toKerIsLocalized (.powers r) p q a
  have : IsLocalizedModule (.powers r) L := LinearMap.toKerLocalized_isLocalizedModule B _ p q a
  let eT := specKernelSectionEquiv g ⊤
  let eD := specKernelSectionEquiv g D
  let t := LinearEquiv.ofEq _ _ (congrArg LinearMap.ker h.symm)
  let e := t.trans eD.symm
  have hcomp : k = e.toLinearMap.comp (L.comp eT.toLinearMap) := by
    ext z
    apply eD.injective
    apply Subtype.ext
    change (eD (k z)).val = (eD (e (L (eT z)))).val
    have hD : (eD (e (L (eT z)))).val = p (eT z).val :=
      congrArg (fun x : b.ker => x.val) (eD.apply_symm_apply (t (L (eT z))))
    rw [hD]
    change (specKernelSectionEquiv g D (k z)).val = p (specKernelSectionEquiv g ⊤ z).val
    rw [specKernelSectionEquiv_coe, specKernelSectionEquiv_coe]
    exact specBasicOpenModuleRestriction_naturality (kernel.ι g) r z
  change IsLocalizedModule (.powers r) k
  rw [hcomp]
  let : IsLocalizedModule (.powers r) (L.comp eT.toLinearMap) :=
    IsLocalizedModule.of_linearEquiv_right _ _ eT
  exact IsLocalizedModule.of_linearEquiv _ _ e

end Affine

/-- The kernel of a morphism of quasi-coherent scheme modules is quasi-coherent. -/
theorem isQuasicoherent_kernel {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (g : M ⟶ N) :
    (kernel g).IsQuasicoherent := by
  apply isQuasicoherent_of_affineSpecRestrictions
  intro U hU
  let F := restrictFunctor hU.fromSpec
  let G := Scheme.Modules.toPresheaf (Spec Γ(X, U))
  let A := Scheme.Modules.toPresheaf X
  let B := (Functor.whiskeringLeft (Spec Γ(X, U)).Opensᵒᵖ X.Opensᵒᵖ AddCommGrpCat.{u}).obj
      hU.fromSpec.opensFunctor.op
  let H := A ⋙ B
  let e : F ⋙ G ≅ H := Iso.refl _
  have : PreservesFiniteLimits A := by dsimp only [A]; infer_instance
  have : PreservesFiniteLimits B := by dsimp only [B]; infer_instance
  have : PreservesFiniteLimits H := comp_preservesFiniteLimits A B
  have : PreservesFiniteLimits (F ⋙ G) := preservesFiniteLimits_of_natIso e.symm
  have : PreservesFiniteLimits F := preservesFiniteLimits_of_reflects_of_preserves F G
  have : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have : (kernel (F.map g)).IsQuasicoherent := affineKernel_isQuasicoherent (F.map g)
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
    (PreservesKernel.iso F g).symm this

end QtSelection.Geometry.Canonical
