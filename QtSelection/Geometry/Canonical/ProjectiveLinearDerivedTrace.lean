import QtSelection.Geometry.Canonical.ProjectiveDerivedTrace
import QtSelection.Geometry.Canonical.ProjectiveHomogeneousDuality
import QtSelection.Geometry.Canonical.ProjectivePositiveCohomology
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Cohomology.NativeOrderedCechGlobalSections
import QtSelection.Geometry.Cohomology.SchemeLinearCechDerived

/-!
# The projective trace in modules over the base ring

The ordered affine Čech calculation gives the right-derived section modules with their
original base action. The canonical trace and the duality of complementary monomials
are linear over that base ring.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace
open CategoryTheory CategoryTheory.Limits Opposite
open QtSelection.Geometry.Cohomology
open QtSelection.Geometry.Canonical.ProjectiveCech
open QtSelection.Geometry.Cohomology.IncreasingCech
open Scheme.Modules

namespace QtSelection.Geometry.Cohomology

universe u

/-- The natural degree-zero augmentation of an ordered affine cover is an isomorphism over the
base affine ring. -/
def linearCechDegreeZeroIsoOfAffineCover {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) (K : X.OrderedAffineCover) : LinearCechDegreeZeroIso f K.U := by
  let H := linearCechFunctor f K.U ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} R)
    (ComplexShape.up ℕ) 0
  let e : schemeLinearSections f ⊤ ≅ H :=
    NatIso.ofComponents (fun M ↦ (coordinateHomologyZeroGlobalSectionsIso f M K).symm) fun {M N} φ ↦ by
      exact coordinateHomologyZeroGlobalSectionsIso_inv_naturality f M K ((schemeModuleSectionFunctor f).map φ)
  exact e.symm ≪≫ eqToIso (congrArg (schemeLinearSections f) K.iSup_eq_top.symm)

end QtSelection.Geometry.Cohomology

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

section CanonicalTrace

variable (R : Type u) [CommRing R] (m : ℕ)

local notation "P" => projectiveSpace R (m + 1)
local notation "K" => stdCoverPullback (𝟙 P)
local notation "f" => (𝟙 P) ≫ projectiveSpaceToSpec R (m + 1)

set_option synthInstance.maxHeartbeats 200000 in

/-- The positive coordinate frames give quasi-coherence of the positive twists. -/
instance positiveTwistingSheaf_isQuasicoherent (e : ℕ) :
    (positiveTwistingSheaf R (m + 1) e).IsQuasicoherent :=
  isQuasicoherent_glueOfCocycle (positiveTwistingCocycle R (m + 1) e) (iSup_twistingCover R (m + 1))

end CanonicalTrace

end QtSelection.Geometry.Canonical.ProjectiveSpace
