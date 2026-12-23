import QtSelection.Geometry.Canonical.AffineCoherentPushforward
import QtSelection.Geometry.Canonical.ProjectiveTwistAffineFrames
import QtSelection.Geometry.Canonical.SchemeModuleInternalHomStalkTransport
import QtSelection.Geometry.Canonical.SchemeModuleReflectedInternalHom
import QtSelection.Geometry.Cohomology.StructureUnitQuasicoherent
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Quasi-coherence of the internal Hom from a finite affine module
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Canonical

universe u


/-- The native internal Hom from a quasi-coherent module with finitely
presented affine sections to a quasi-coherent module is quasi-coherent. -/
theorem schemeModuleInternalHom_isQuasicoherent {X : Scheme.{u}} (M N : X.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.FinitePresentation Γ(X, U.1) Γ(M, U.1)) :
    (schemeModuleInternalHom M N).IsQuasicoherent := by
  apply Scheme.Modules.isQuasicoherent_of_affineSpecRestrictions
  intro U hU
  let j := hU.fromSpec
  let R := Γ(X, U)
  let A := ModuleCat.of R Γ(M, U)
  let B := ModuleCat.of R Γ(N, U)
  let : Module.FinitePresentation R A := hM ⟨U, hU⟩
  let eM := quasicoherentRestrictFromSpecIsoTildeSections M hU
  let eN := quasicoherentRestrictFromSpecIsoTildeSections N hU
  let e := schemeModuleInternalHomRestrictIso j M N ≪≫
    schemeModuleInternalHomSourceIso eM.symm (N.restrict j) ≪≫
    (schemeModuleInternalHomTargetFunctor (tilde A)).mapIso eN ≪≫ tildeInternalHomIso A B
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso e.symm inferInstance

/-- For a finite morphism, the dual of its structure direct image with
values in a quasi-coherent coefficient module is quasi-coherent. -/
theorem finiteStructurePushforwardInternalHom_isQuasicoherent {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] (p : Y ⟶ X) [IsFinite p] (N : X.Modules) [N.IsQuasicoherent] :
    (schemeModuleInternalHom ((Scheme.Modules.pushforward p).obj
      (SheafOfModules.unit Y.ringCatSheaf)) N).IsQuasicoherent := by
  let O := SheafOfModules.unit Y.ringCatSheaf
  let M := (Scheme.Modules.pushforward p).obj O
  let : O.IsQuasicoherent := Cohomology.structureUnit_isQuasicoherent Y
  let : M.IsQuasicoherent := isQuasicoherent_affinePushforward p O
  apply schemeModuleInternalHom_isQuasicoherent M N
  intro U
  let R := Γ(X, U.1)
  let A := Γ(Y, p ⁻¹ᵁ U.1)
  let : Algebra R A := (p.app U.1).hom.toAlgebra
  let : Module.Finite R A := p.finite_app U.1 U.2
  let : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  change Module.FinitePresentation R A
  exact Module.finitePresentation_of_finite R A

end QtSelection.Geometry.Canonical
