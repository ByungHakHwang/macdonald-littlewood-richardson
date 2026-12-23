import QtSelection.Geometry.Canonical.RelativeExteriorAffine
import QtSelection.Geometry.Canonical.TopExteriorCoordinate
import Mathlib.RingTheory.LocalRing.Module

/-!
# Coefficient canonical frames on affine schemes
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module

namespace QtSelection.Geometry.Canonical

universe u


variable (K R : Type u) [CommRing K] [CommRing R] [aKR : Algebra K R]

/-- The coefficient top exterior sheaf is trivialized by the displayed
coefficient cotangent basis. -/
def affineBaseCanonicalLineIsoUnit {d : ℕ}
    (b : Basis (Fin d) R (CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap K R)))) :
    relativeExteriorCotangentSheaf K (Spec.algebraMap K R) d ≅
      SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf := by
  let _ : Algebra K R := (algebraMap K R).toAlgebra
  let b₀ : Basis (Fin d) R (KaehlerDifferential K R) := b
  exact relativeExteriorCotangentSpecIsoTilde K (CommRingCat.of R) d ≪≫
    (tilde.functor (CommRingCat.of R)).mapIso (topExteriorCoordinate b₀).toModuleIso ≪≫ tildeSelf

/-- The coefficient cotangent basis required for determinant transitivity
exists over a local base with finite formally smooth differentials. -/
def affineBaseCotangentFinBasisOfLocal [IsLocalRing R] [Algebra.FormallySmooth K R]
    [Module.Finite R (KaehlerDifferential K R)] :
    Basis (Fin (Module.finrank R (KaehlerDifferential K R))) R
      (CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap K R))) := by
  let _ : Module.Flat R (KaehlerDifferential K R) := Module.Flat.of_projective
  let _ : Module.Free R (KaehlerDifferential K R) := Module.free_of_flat_of_isLocalRing
  let d := Module.finrank R (KaehlerDifferential K R)
  let B (a : Algebra K R) : Type u := by
    let _ : Algebra K R := a
    exact Basis (Fin d) R (KaehlerDifferential K R)
  have h : B aKR = B ((algebraMap K R).toAlgebra) :=
    congrArg B (@toAlgebra_algebraMap K R _ _ aKR).symm
  exact cast h (Module.finBasis R (KaehlerDifferential K R))

end QtSelection.Geometry.Canonical
