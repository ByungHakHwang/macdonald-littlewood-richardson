import QtSelection.Geometry.Canonical.ProjectiveNegativeAcyclic
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Cohomology.NativeOrderedCechHomology

/-!
# Homology of negative twists on the ordered standard projective cover

The negative twist computation gives the top Laurent quotient and trace in the categorical
increasing Čech complex. It also gives the vanishing in the other degrees.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.ProjSpace
open CategoryTheory.Limits
open QtSelection.Geometry.Canonical.ProjectiveCech
open QtSelection.Geometry.Cohomology.IncreasingCech

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

variable (R : Type u) [CommRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "N" => (m + 1)
local notation "Cover" => stdCoverPullback (𝟙 (projectiveSpace R (m + 1)))

/-- The standard increasing Čech complex of the negative twisting sheaf. -/
abbrev negativeTwistingCechComplex (e : ℕ) : CochainComplex (ModuleCat R) ℕ :=
  QtSelection.Geometry.Cohomology.IncreasingCech.complex (Cover).U
    (sectionFunctor (negativeTwistingSectionPresheaf R N e))

/-- Strictly negative twists have zero categorical Čech homology in degree zero. -/
theorem negativeTwistingCech_isZero_homology_zero (e : ℕ) (he : 0 < e) :
    IsZero ((negativeTwistingCechComplex R m e).homology 0) :=
  (ModuleCat.isZero_of_iff_subsingleton.mpr
    (actualNegativeCech_subsingleton_zero R m e he)).of_iso
      (coordinateHomologyZeroIso (negativeTwistingSectionPresheaf R N e) (Cover))

/-- Positive categorical Čech homology vanishes outside the top degree. -/
theorem negativeTwistingCech_isZero_homology_of_ne_top (e p : ℕ) (h : p ≠ m) :
    IsZero ((negativeTwistingCechComplex R m e).homology (p + 1)) :=
  (ModuleCat.isZero_of_iff_subsingleton.mpr
    (actualNegativeCech_subsingleton_of_ne_top R m e p h)).of_iso
      (coordinateHomologyIso (negativeTwistingSectionPresheaf R N e) (Cover) p)

end QtSelection.Geometry.Canonical.ProjectiveSpace
