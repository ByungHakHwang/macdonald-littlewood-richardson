import QtSelection.Geometry.Canonical.AffineExteriorFrame
import QtSelection.Geometry.Canonical.FrameCocycleGlue
import QtSelection.Geometry.Canonical.ProjectiveChartExteriorGenerator
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# The relative canonical line of projective space

The actual negative twist with exponent the number of homogeneous
coordinates is the top relative exterior cotangent sheaf. The comparison
sends each glued frame to the oriented wedge of coordinate-ratio
differentials.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite
open Scheme.Modules

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1 + 1)) R
local notation "L" => relativeExteriorCotangentSheaf R (projectiveSpaceToSpec R (n + 1)) (n + 1)
local notation "V" => twistingCover R (n + 1)
local notation "c" => negativeTwistingCocycle R (n + 1) (n + 2)

/-- The projective volume section freely generates the relative
canonical line in its standard chart. -/
theorem projectiveExteriorVolume_isFrame (i : ULift.{u} (Fin (n + 1 + 1))) :
    IsFrameOn (M := L) (U := V i) (projectiveExteriorVolume R n i.down le_rfl) (V i) := by
  have hV : IsAffineOpen (V i) :=
    Proj.isAffineOpen_basicOpen 𝒜 (MvPolynomial.X i.down) (X_mem_one R (n + 1) i.down) one_pos
  exact isFrameOn_relativeExteriorCotangentSheafify_of_isAffineOpen R (projectiveSpaceToSpec R (n + 1)) (n + 1)
    hV (projectiveExteriorForm R n i.down le_rfl) (projectiveExteriorForm_bijective_smul R i.down)

/-- The relative canonical line of the actual projective space of
dimension `n+1` is its native negative twist of degree `-(n+2)`. -/
def projectiveCanonicalLineIso : negativeTwistingSheaf R (n + 1) (n + 2) ≅ L :=
  frameCocycleGlueIso c (fun i => projectiveExteriorVolume R n i.down le_rfl)
    (projectiveExteriorVolume_isFrame R n) (projectiveExteriorVolume_transition R n)
      (iSup_twistingCover R (n + 1))

@[simp] theorem projectiveCanonicalLineIso_hom_glueFrame
    (i : ULift.{u} (Fin (n + 1 + 1))) :
    (projectiveCanonicalLineIso R n).hom.app (V i) (glueFrame c i) =
      projectiveExteriorVolume R n i.down le_rfl :=
  frameCocycleGlueIso_hom_app_glueFrame c (fun i => projectiveExteriorVolume R n i.down le_rfl)
    (projectiveExteriorVolume_isFrame R n) (projectiveExteriorVolume_transition R n)
      (iSup_twistingCover R (n + 1)) i

end QtSelection.Geometry.Canonical.ProjectiveSpace
