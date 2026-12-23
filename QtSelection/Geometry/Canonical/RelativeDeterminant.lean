import QtSelection.Geometry.Canonical.RelativeCotangent
import QtSelection.Geometry.Canonical.ExteriorPresheaf

/-!
# Exterior differentials over an affine base
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Canonical

universe u

variable (S : Type u) [CommRing S] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of S))

/-- Exterior powers of the sectionwise relative cotangent modules. -/
def relativeExteriorCotangentPresheaf (n : ℕ) : X.PresheafOfModules :=
  exteriorPresheaf (relativeCotangentPresheaf S f) n

/-- The sheaf of exterior differentials, obtained by sheafifying the
exterior powers of the sectionwise relative differentials. -/
def relativeExteriorCotangentSheaf (n : ℕ) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (relativeExteriorCotangentPresheaf S f n)

end QtSelection.Geometry.Canonical
