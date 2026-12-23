import QtSelection.Geometry.Canonical.ProjectiveTwistAffineFrames
import QtSelection.Geometry.Canonical.TildeAffinePushforward
import QtSelection.Geometry.Cohomology.OpenImmersionPushforwardBaseChange

/-!
# A closed immersion direct image on an affine ambient open
-/

noncomputable section

open AlgebraicGeometry CategoryTheory QtSelection.Geometry.Cohomology

namespace QtSelection.Geometry.Canonical

universe u

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  {U : Y.Opens} (hU : IsAffineOpen U)

/-- Over an affine ambient open, the closed direct image is the pushforward
along the actual map of affine spectra of section rings. -/
def closedImmersionAffinePushforwardRestrictIso (M : X.Modules) :
    ((Scheme.Modules.pushforward i).obj M).restrict hU.fromSpec ≅
      (Scheme.Modules.pushforward (Spec.map (i.app U))).obj (M.restrict (hU.preimage i).fromSpec) := by
  let hV := hU.preimage i
  have hcomm : hV.fromSpec ≫ i = Spec.map (i.app U) ≫ hU.fromSpec := by
    rw [i.app_eq_appLE (U := U)]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec i hU hV le_rfl).symm
  have hrange : hV.fromSpec.opensRange = i ⁻¹ᵁ hU.fromSpec.opensRange := by
    rw [IsAffineOpen.opensRange_fromSpec, IsAffineOpen.opensRange_fromSpec]
  exact (pushforwardRestrictIsoOfOpenSquare i (Spec.map (i.app U)) hU.fromSpec hV.fromSpec hcomm hrange).app M

/-- The affine direct image is the associated module of the original
module's sections with scalars restricted along the closed section map. -/
def closedImmersionAffinePushforwardIsoTilde (M : X.Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward i).obj M).restrict hU.fromSpec ≅
      tilde ((ModuleCat.restrictScalars (i.app U).hom).obj
        (ModuleCat.of Γ(X, i ⁻¹ᵁ U) Γ(M, i ⁻¹ᵁ U))) := by
  let hV := hU.preimage i
  let S := Γ(X, i ⁻¹ᵁ U)
  let F := Scheme.Modules.pushforward (Spec.map (i.app U))
  let e := quasicoherentRestrictFromSpecIsoTildeSections M hV
  exact closedImmersionAffinePushforwardRestrictIso i hU M ≪≫ F.mapIso e ≪≫
    tildePushforwardAffineIso (i.app U) (ModuleCat.of S Γ(M, i ⁻¹ᵁ U))

/-- The sections of the actual affine direct image are the original
sections as modules over the closed quotient map's domain. -/
def closedImmersionAffinePushforwardSectionsIso (M : X.Modules) [M.IsQuasicoherent] :
    (moduleSpecΓFunctor (R := Γ(Y, U))).obj (((Scheme.Modules.pushforward i).obj M).restrict hU.fromSpec) ≅
      (ModuleCat.restrictScalars (i.app U).hom).obj (ModuleCat.of Γ(X, i ⁻¹ᵁ U) Γ(M, i ⁻¹ᵁ U)) := by
  let R := Γ(Y, U)
  let G := moduleSpecΓFunctor (R := R)
  let E := (ModuleCat.restrictScalars (i.app U).hom).obj (ModuleCat.of Γ(X, i ⁻¹ᵁ U) Γ(M, i ⁻¹ᵁ U))
  exact G.mapIso (closedImmersionAffinePushforwardIsoTilde i hU M) ≪≫
    ((tilde.toTildeΓNatIso (R := R)).app E).symm

end QtSelection.Geometry.Canonical
