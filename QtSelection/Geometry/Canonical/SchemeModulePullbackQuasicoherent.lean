import QtSelection.Geometry.Canonical.SchemeModuleTensorDualPullbackAffineOpen

/-!
# Quasicoherence for pullback on an affine preimage cover
-/

noncomputable section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace QtSelection.Geometry.Canonical

open Scheme.Modules

universe u v

private def schemeModulePresentationOverOfSpecTilde {X : Scheme.{u}} (M : X.Modules)
    {U : X.Opens} (hU : IsAffineOpen U) (P : ModuleCat.{u} Γ(X, U))
    (e : M.restrict hU.fromSpec ≅ tilde P) : (M.over U).Presentation := by
  let A : SheafOfModules.{u} (Spec Γ(X, U)).ringCatSheaf := tilde P
  let p : A.Presentation :=
    presentationTilde P Set.univ Submodule.span_univ _ (Submodule.span_eq _)
  let q := p.ofIsIso ((sheafOfModulesEquivalence (Spec Γ(X, U))).functor.mapIso e.symm).hom
  let i := hU.isoSpec.hom
  let r := (restrictFunctorComp i hU.fromSpec).symm.app M ≪≫
    (restrictFunctorCongr hU.isoSpec_hom_fromSpec).app M
  let q' := (presentationRestrict i q).ofIsIso
    ((sheafOfModulesEquivalence U.toScheme).functor.mapIso r).hom
  let F := (sheafOfModulesEquivalence U.toScheme).inverse ⋙ (overEquiv U).inverse
  have : PreservesColimitsOfSize.{u, u} (sheafOfModulesEquivalence U.toScheme).inverse :=
    (sheafOfModulesEquivalence U.toScheme).symm.toAdjunction.leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{u, u} (overEquiv U).inverse :=
    (overEquiv U).symm.toAdjunction.leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{u, u} F := comp_preservesColimits _ _
  let z : (overEquiv U).inverse.obj (M.restrict U.ι) ≅ M.over U :=
    (overEquiv U).inverse.mapIso ((overFunctorEquiv U).app M).symm ≪≫
      ((overEquiv U).unitIso.app (M.over U)).symm
  exact (q'.map F (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm).ofIsIso z.hom

/-- Affine associated-module presentations on a cover give quasicoherence. -/
theorem schemeModuleIsQuasicoherent_of_affineSpecCover {X : Scheme.{u}} (M : X.Modules)
    {ι : Type v} (B : ι → X.Opens) (hB : IsOpenCover B) (hU : ∀ i, IsAffineOpen (B i))
    (hM : ∀ i, (M.restrict (hU i).fromSpec).IsQuasicoherent) : M.IsQuasicoherent := by
  let q : M.QuasicoherentData :=
    { I := ι
      X := B
      coversTop := by rw [Opens.coversTop_iff]; exact hB
      presentation := fun i ↦ by
        let _ : (M.restrict (hU i).fromSpec).IsQuasicoherent := hM i
        exact schemeModulePresentationOverOfSpecTilde M (hU i) _
          (asIso (M.restrict (hU i).fromSpec).fromTildeΓ).symm }
  exact q.isQuasicoherent

/-- Affine preimages in a covering give quasicoherence of the actual pullback. -/
theorem schemeModulePullback_isQuasicoherent_of_affineCover {X Y : Scheme.{u}} (f : Y ⟶ X)
    (M : X.Modules) [M.IsQuasicoherent] {ι : Type v} (B : ι → X.Opens)
    (hB : IsOpenCover (fun i ↦ f ⁻¹ᵁ B i))
    (hU : ∀ i, IsAffineOpen (B i)) (hV : ∀ i, IsAffineOpen (f ⁻¹ᵁ B i)) :
    ((Scheme.Modules.pullback f).obj M).IsQuasicoherent := by
  apply schemeModuleIsQuasicoherent_of_affineSpecCover _ _ hB hV
  intro i
  exact (SheafOfModules.isQuasicoherent
    (Spec Γ(Y, f ⁻¹ᵁ B i)).ringCatSheaf).prop_of_iso
    (schemeModulePullbackAffineOpenIso f (hU i) (hV i) M).symm inferInstance

/-- On an affine chart where the sections are finite projective, the dual is
quasicoherent. -/
theorem schemeModuleInternalDual_restrictFromSpec_isQuasicoherent {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U)
    [Module.Finite Γ(X, U) Γ(M, U)] [Module.Projective Γ(X, U) Γ(M, U)] :
    ((schemeModuleInternalHom M (SheafOfModules.unit X.ringCatSheaf)).restrict hU.fromSpec).IsQuasicoherent := by
  let R := Γ(X, U)
  let P : ModuleCat.{u} R := ModuleCat.of R Γ(M, U)
  let _ : Module.FinitePresentation R P := Module.finitePresentation_of_projective R P
  let i := hU.fromSpec
  let eM := quasicoherentRestrictFromSpecIsoTildeSections M hU
  let e := schemeModuleInternalHomRestrictIso i M (SheafOfModules.unit X.ringCatSheaf) ≪≫
    (schemeModuleInternalHomTargetFunctor (M.restrict i)).mapIso (Scheme.Modules.restrictUnitIso i) ≪≫
    (schemeModuleInternalHomFunctor (SheafOfModules.unit (Spec R).ringCatSheaf)).mapIso eM.symm.op ≪≫
    tildeInternalHomIso P (ModuleCat.of R R)
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso e.symm inferInstance

end QtSelection.Geometry.Canonical
