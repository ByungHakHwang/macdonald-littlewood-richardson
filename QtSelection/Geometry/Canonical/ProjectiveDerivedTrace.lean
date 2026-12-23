import QtSelection.Geometry.Canonical.ProjectiveCanonicalCechTrace
import QtSelection.Geometry.Canonical.ProjectiveNegativeQuasicoherence
import QtSelection.Geometry.Canonical.ProjectiveOrdinaryCechHomology
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Cohomology.AffineOrderedCechComparison

/-!
# Derived sections of negative projective twists

The standard coordinate intersections are affine. The comparison with derived sections
carries the negative twist calculation and the canonical trace to the cohomology of
actual projective-space sheaves.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace
open CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Cohomology.Basis Stacks.CategoryTheory.CechComplex
open QtSelection.Geometry.Cohomology
open QtSelection.Geometry.Cohomology.IncreasingCech

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

section StandardCover

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "P" => projectiveSpace R n
local notation "K" => stdCoverPullback (𝟙 P)

/-- Intersections of standard projective coordinate opens are affine. -/
theorem standardProjectiveCover_isAffineInter (q : ℕ)
    (x : IncreasingCech.Index (K).ι q) :
    IsAffineOpen (inter (K).U x.val) := by
  rw [inter_eq_iInf]
  exact IsAffineOpen.iInf fun i ↦ (K).isAffineOpen (x.val i)

end StandardCover

section NegativeTwists

variable (R : Type u) [CommRing R] (m : ℕ)

local notation "P" => projectiveSpace R (m + 1)
local notation "L" => relativeExteriorCotangentSheaf R (projectiveSpaceToSpec R (m + 1)) (m + 1)

set_option synthInstance.maxHeartbeats 200000 in
/-- The top relative differential sheaf is quasi-coherent by the canonical twisting isomorphism. -/
instance projectiveCanonical_isQuasicoherent : (L).IsQuasicoherent := by
  let M := negativeTwistingSheaf R (m + 1) (m + 2)
  let e : (M : SheafOfModules.{u} (P).ringCatSheaf) ≅ (L : SheafOfModules.{u} (P).ringCatSheaf) :=
    projectiveCanonicalLineIso R m
  exact (SheafOfModules.isQuasicoherent (P).ringCatSheaf).prop_of_iso e
    (negativeTwistingSheaf_isQuasicoherent R (m + 1) (m + 2))

end NegativeTwists

end QtSelection.Geometry.Canonical.ProjectiveSpace
