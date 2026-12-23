import QtSelection.Geometry.Canonical.ExtOfPairedCechTotalsNaturality
import QtSelection.Geometry.Canonical.PolynomialResolutionTwistCechDifferential
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Duality of the two native Čech rows
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.Limits
open CochainComplex HomologicalComplex
open QtSelection.Geometry.Cohomology QtSelection.Algebra

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] [Nontrivial R] {m lower len len' : ℕ}
  {M M' : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}

local notation "N" => (m + 1)
local notation "J" => ((m + 1 : ℕ) : ℤ)
local notation "CP" => projectiveSpace R (m + 1)
local notation "F" => (𝟙 CP) ≫ projectiveSpaceToSpec R N
local notation "Cover" => stdCoverPullback (𝟙 CP)
local notation "C" => polynomialResolutionTwistCochainComplex
local notation "D" => polynomialResolutionTwistDualComplex
local notation "B" => orderedSchemeCechBicomplex F (Scheme.OrderedAffineCover.U (Cover))
local notation "Row" => fun K q => bicomplexColumnCohomology (B K) q

variable (P : FiniteGradedFreeResolution M len) (hLower : m + 2 ≤ lower)

/-- The actual positive canonical-dual Čech row is the reflected linear dual
of the negative resolution's projective cohomology row. -/
def polynomialResolutionTwistCechDualIso :
    Row (D P) 0 ≅ cochainLinearDual (Row (C P) J) :=
  cochainLinearDualIso_of_adjoint _ _ (polynomialResolutionTwistCechPair P hLower) (polynomialResolutionTwistCechPair_d P hLower)

end QtSelection.Geometry.Canonical.ProjectiveSpace
