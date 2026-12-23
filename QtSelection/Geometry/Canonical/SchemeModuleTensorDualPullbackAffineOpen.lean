import QtSelection.Geometry.Canonical.SchemeModuleAffineTensorDualPullback
import QtSelection.Geometry.Canonical.SchemeModulePullbackOpenSquare
import QtSelection.Geometry.Canonical.ProjectiveTwistAffineFrames
import QtSelection.Geometry.Canonical.SchemeModuleInternalHomStalkTransport
import QtSelection.Geometry.Canonical.TensorOpenRestriction

/-!
# Tensor and dual pullback on the actual affine preimage charts
-/

noncomputable section

set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Canonical

universe u

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens}
  (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

local notation "g" => Spec.map (f.app U)
local notation "i" => hU.fromSpec
local notation "j" => hV.fromSpec
local notation "L" => Scheme.Modules.pullback f
local notation "L'" => Scheme.Modules.pullback (g)

local notation "square" => schemeModulePullbackOpenSquareIso f (g) (i) (j)
  (fromSpec_comp_eq_specMap_app_comp_fromSpec f hU hV)

/-- The actual pullback restricted to an affine preimage chart identifies
with the associated module after extension of the chart's scalars. -/
def schemeModulePullbackAffineOpenIso (M : X.Modules) [M.IsQuasicoherent] :
    ((L).obj M).restrict (j) ≅
      tilde ((ModuleCat.extendScalars (f.app U).hom).obj (ModuleCat.of Γ(X, U) Γ(M, U))) :=
  (square).app M ≪≫
    (L').mapIso (quasicoherentRestrictFromSpecIsoTildeSections M hU) ≪≫
    tildePullbackAffineIso (f.app U) (ModuleCat.of Γ(X, U) Γ(M, U))

end QtSelection.Geometry.Canonical
