import QtSelection.Geometry.Canonical.SchemeModuleAffineInternalHomSections
import QtSelection.Geometry.Canonical.AffineCoinduction
import QtSelection.Geometry.Canonical.AffineStructurePushforwardScalarExtension
import QtSelection.Geometry.Cohomology.StructureDirectImage

/-!
# The affine ordered action on sections of a finite direct-image dual
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

open Cohomology

universe u

set_option quotPrecheck false

variable {X Y : Scheme.{u}} (q : Y ⟶ X) {U : X.Opens} (hU : IsAffineOpen U)

local notation "RingU" => Γ(X, U)
local notation "A" => Γ(Y, q ⁻¹ᵁ U)
local notation "P" => Scheme.Modules.pushforward q
local notation "E" => (P).obj (structureModule Y)
local notation "D" => schemeModuleInternalHom (E) (structureModule X)

local instance affinePushforwardDualSectionsAlgebra : Algebra RingU A := (q.app U).hom.toAlgebra

/-- The original scalar-restricted module of the affine source ring is
literally the structure direct image's section module. -/
def affineStructurePushforwardSectionsEquiv : Γ(E, U) ≃ₗ[RingU] A :=
  LinearEquiv.refl RingU A

variable [((Scheme.Modules.pushforward q).obj (structureModule Y)).IsQuasicoherent]

/-- Sections of the actual internal dual on an affine chart identify with
the coinduced dual of the source's actual section algebra. -/
def affineStructurePushforwardDualSectionsEquiv : Γ(D, U) ≃ₗ[RingU] affineAlgebraDual RingU A :=
  (schemeModuleAffineInternalHomSectionsEquiv (E) (structureModule X) hU).trans
    ((LinearEquiv.arrowCongr (affineStructurePushforwardSectionsEquiv q)
      (LinearEquiv.refl RingU RingU)).trans (AffineCoinduced.linearEquiv RingU A RingU).symm)

/-- The identification of affine dual sections is evaluation on actual
structure sections of the source preimage. -/
theorem affineStructurePushforwardDualSectionsEquiv_eval (φ : Γ(D, U)) (x : A) :
    (affineStructurePushforwardDualSectionsEquiv q hU φ).eval x =
      schemeModuleInternalHomSectionEval (E) (structureModule X) U φ x := by
  exact schemeModuleAffineInternalHomSectionsEquiv_apply (E) (structureModule X) hU φ x

/-- Native precomposition by a global source function acts on the affine
coinduced dual by the restriction of that ordered coefficient. -/
theorem affineStructurePushforwardDualSectionsEquiv_scalar (b : Γ(Y, ⊤)) (φ : Γ(D, U)) :
    affineStructurePushforwardDualSectionsEquiv q hU
        ((schemeModuleInternalHomPrecomp (N := structureModule X)
          ((P).map (schemeModuleGlobalScalar (structureModule Y) b))).app U φ) =
      Y.presheaf.map (q ⁻¹ᵁ U).leTop.op b • affineStructurePushforwardDualSectionsEquiv q hU φ := by
  apply AffineCoinduced.ext
  intro x
  rw [AffineCoinduced.eval_smul, affineStructurePushforwardDualSectionsEquiv_eval,
    affineStructurePushforwardDualSectionsEquiv_eval, schemeModuleInternalHomSectionEval_precomp]
  have hx : ((P).map (schemeModuleGlobalScalar (structureModule Y) b)).app U x =
      Y.presheaf.map (q ⁻¹ᵁ U).leTop.op b * x :=
    schemeModuleGlobalScalar_pushforward_app q (structureModule Y) b U x
  exact congrArg (fun y : Γ(E, U) ↦ schemeModuleInternalHomSectionEval (E) (structureModule X) U φ y) hx

end QtSelection.Geometry.Canonical
