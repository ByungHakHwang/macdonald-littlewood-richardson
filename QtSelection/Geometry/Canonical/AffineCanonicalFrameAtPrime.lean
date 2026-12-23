import QtSelection.Geometry.Canonical.AffineCanonicalFrame
import Mathlib.RingTheory.Smooth.Locus

/-!
# Coefficient canonical frames after prime localization
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module

namespace QtSelection.Geometry.Canonical

universe u


variable (K A : Type u) [CommRing K] [CommRing A] [Algebra K A]
  [Algebra.Smooth K A] (p : Ideal A) [p.IsPrime]

local notation "Rₚ" => Localization.AtPrime p

/-- Finite smooth coefficients supply a cotangent basis on the local
affine base at any prime. -/
def affineBaseCotangentFinBasisAtPrime :
    Basis (Fin (Module.finrank Rₚ (KaehlerDifferential K Rₚ))) Rₚ
      (CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap K Rₚ))) := by
  letI : Algebra.EssFiniteType A Rₚ := Algebra.EssFiniteType.of_isLocalization Rₚ p.primeCompl
  letI : Algebra.EssFiniteType K Rₚ := Algebra.EssFiniteType.comp K A Rₚ
  letI : Algebra.FormallySmooth A Rₚ := Algebra.FormallySmooth.of_isLocalization p.primeCompl
  letI : Algebra.FormallySmooth K Rₚ := Algebra.FormallySmooth.comp K A Rₚ
  exact affineBaseCotangentFinBasisOfLocal K Rₚ

end QtSelection.Geometry.Canonical
