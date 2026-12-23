import QtSelection.Geometry.Canonical.AffinePushforwardDualSections
import QtSelection.Geometry.Canonical.SchemeModuleAffineTensorSections
import QtSelection.Geometry.Canonical.SchemeModuleTwistedDualPullbackAction

/-!
# Native ordered coefficients on an affine twisted direct-image dual
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

open Cohomology

universe u

set_option quotPrecheck false

variable {X Y : Scheme.{u}} (q : Y ⟶ X) (W : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)

local notation "RingU" => Γ(X, U)
local notation "A" => Γ(Y, q ⁻¹ᵁ U)
local notation "P" => Scheme.Modules.pushforward q
local notation "E" => (P).obj (structureModule Y)
local notation "D" => schemeModuleInternalHom (E) (structureModule X)
local notation "T" => schemeModuleTensor (D) W

local instance affinePushforwardTwistedDualSectionsAlgebra : Algebra RingU A := (q.app U).hom.toAlgebra

local notation "TwistModel" => affineAlgebraDual RingU A ⊗[RingU] Γ(W, U)

variable [((Scheme.Modules.pushforward q).obj (structureModule Y)).IsQuasicoherent] [W.IsQuasicoherent]
  [(schemeModuleInternalHom ((Scheme.Modules.pushforward q).obj (structureModule Y))
    (structureModule X)).IsQuasicoherent]

/-- The affine sections of the twisted dual have the coefficient model
obtained by tensoring the coinduced dual with the actual twist sections. -/
def affineStructurePushforwardTwistedDualSectionsEquiv : Γ(T, U) ≃ₗ[RingU] TwistModel :=
  (schemeModuleAffineTensorSectionsIso (D) W hU).toLinearEquiv.symm.trans
    (TensorProduct.congr (affineStructurePushforwardDualSectionsEquiv q hU) (LinearEquiv.refl RingU Γ(W, U)))

/-- The affine twisted-dual comparison preserves pure tensor sections. -/
theorem affineStructurePushforwardTwistedDualSectionsEquiv_tensorSection
    (φ : Γ(D, U)) (w : Γ(W, U)) :
    affineStructurePushforwardTwistedDualSectionsEquiv q W hU (schemeModuleTensorSection (D) W U φ w) =
      affineStructurePushforwardDualSectionsEquiv q hU φ ⊗ₜ[RingU] w := by
  let e := schemeModuleAffineTensorSectionsIso (D) W hU
  rw [← schemeModuleAffineTensorSectionsIso_hom_tmul (D) W hU φ w]
  change (TensorProduct.congr (affineStructurePushforwardDualSectionsEquiv q hU)
    (LinearEquiv.refl RingU Γ(W, U))) (e.toLinearEquiv.symm (e.toLinearEquiv (φ ⊗ₜ[RingU] w))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply]

/-- The precomposition endomorphism by an ordered function acts on the
affine twisted model by multiplication by its restricted coefficient. -/
theorem affineStructurePushforwardTwistedDualSectionsEquiv_scalar (b : Γ(Y, ⊤)) (x : Γ(T, U)) :
    affineStructurePushforwardTwistedDualSectionsEquiv q W hU
      ((schemeModuleTwistedDualPrecomp W ((P).map (schemeModuleGlobalScalar (structureModule Y) b))).app U x) =
    Y.presheaf.map (q ⁻¹ᵁ U).leTop.op b • affineStructurePushforwardTwistedDualSectionsEquiv q W hU x := by
  let e := schemeModuleAffineTensorSectionsIso (D) W hU
  let s := Y.presheaf.map (q ⁻¹ᵁ U).leTop.op b
  let a := (P).map (schemeModuleGlobalScalar (structureModule Y) b)
  let d := schemeModuleInternalHomPrecomp (N := structureModule X) a
  let t := schemeModuleTwistedDualPrecomp W a
  obtain ⟨z, rfl⟩ := e.toLinearEquiv.surjective x
  change affineStructurePushforwardTwistedDualSectionsEquiv q W hU (t.app U (e.hom z)) =
    s • affineStructurePushforwardTwistedDualSectionsEquiv q W hU (e.hom z)
  induction z using TensorProduct.inductionOn with
  | tmul φ w =>
    rw [show e.hom (φ ⊗ₜ[RingU] w) = schemeModuleTensorSection (D) W U φ w from
      schemeModuleAffineTensorSectionsIso_hom_tmul (D) W hU φ w]
    change affineStructurePushforwardTwistedDualSectionsEquiv q W hU
      ((schemeModuleTensorMap d (𝟙 W)).app U (schemeModuleTensorSection (D) W U φ w)) = _
    rw [schemeModuleTensorMap_app_tensorSection, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply,
      affineStructurePushforwardTwistedDualSectionsEquiv_tensorSection,
      affineStructurePushforwardTwistedDualSectionsEquiv_tensorSection, TensorProduct.smul_tmul']
    exact congrArg (fun v : affineAlgebraDual RingU A ↦ v ⊗ₜ[RingU] w)
      (affineStructurePushforwardDualSectionsEquiv_scalar q hU b φ)
  | add z₁ z₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]

end QtSelection.Geometry.Canonical
