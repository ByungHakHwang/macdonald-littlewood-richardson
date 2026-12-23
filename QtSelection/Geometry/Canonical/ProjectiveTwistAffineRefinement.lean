import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistAffineFrames
import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenPullbackUnit
import QtSelection.Geometry.Canonical.SchemeModuleInternalHomStalkTransport

/-!
# Native free frames on affine refinements of projective charts

The coordinate frames and projective volume give free section modules on
every subopen of a standard chart. On affine subopens these coordinates
also compute the global sections and literal stalks of the restricted
sheaves.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite
open Scheme.Modules Scheme.Modules.GlueOfCocycle

namespace QtSelection.Geometry.Canonical

universe u v


/-- The restriction of a frame gives coordinates linear over the actual
ring of sections of a smaller open. -/
def moduleFrameSectionLinearEquivOfLE {X : Scheme.{u}} {M : X.Modules} {U W : X.Opens}
    {s : Γ(M, U)} (hs : IsFrameOn s U) (h : W ≤ U) : Γ(X, W) ≃ₗ[Γ(X, W)] Γ(M, W) :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton Γ(X, W) Γ(M, W) (M.presheaf.map (homOfLE h).op s)) (hs h h)

namespace ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (m : ℕ)

local notation "P" => projectiveSpace R (m + 1)
local notation "U" => twistingCover R (m + 1)
local notation "Lω" => relativeExteriorCotangentSheaf R (projectiveSpaceToSpec R (m + 1)) (m + 1)
local notation "O₋" => negativeTwistingSheaf R (m + 1)

variable (i : ULift.{u} (Fin (m + 1 + 1)))
  {W : (projectiveSpace R (m + 1)).Opens}
  (hWi : W ≤ twistingCover R (m + 1) i)

include hWi

/-- The restricted projective volume identifies the canonical sections on
a chart subopen with its actual ring of functions. -/
def projectiveCanonicalLineSubopenSectionEquiv : Γ(P, W) ≃ₗ[Γ(P, W)] Γ(Lω, W) :=
  moduleFrameSectionLinearEquivOfLE (projectiveExteriorVolume_isFrame R m i) hWi

@[simp] theorem projectiveCanonicalLineSubopenSectionEquiv_apply (r : Γ(P, W)) :
    projectiveCanonicalLineSubopenSectionEquiv R m i hWi r = r •
      (Lω).presheaf.map (homOfLE hWi).op (projectiveExteriorVolume R m i.down le_rfl) := rfl

variable {I : Type v} [Fintype I] (a : I → ℕ)

local notation "F" => projectiveTwistSheafBiproduct R m a

private def twistSubopenComponentEquiv (j : I) : Γ(P, W) ≃ₗ[Γ(P, W)] Γ((O₋) (a j), W) :=
  moduleFrameSectionLinearEquivOfLE (isFrameOn_glueFrame (negativeTwistingCocycle R (m + 1) (a j)) i) hWi

/-- On every subopen of a standard chart, the finite biproduct has free
section coordinates from the restricted coordinate frames. -/
def projectiveTwistBiproductSubopenSectionEquiv : Γ(F, W) ≃ₗ[Γ(P, W)] (I → Γ(P, W)) :=
  (finiteSheafSectionsEquiv (fun j ↦ (O₋) (a j)) W).trans
    (LinearEquiv.piCongrRight fun j ↦ (twistSubopenComponentEquiv R m i hWi a j).symm)

end ProjectiveSpace

end QtSelection.Geometry.Canonical
