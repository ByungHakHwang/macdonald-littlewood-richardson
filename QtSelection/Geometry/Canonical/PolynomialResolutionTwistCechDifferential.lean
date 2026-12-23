import QtSelection.Geometry.Canonical.PolynomialResolutionTwistCechTerms
import QtSelection.Geometry.Canonical.PolynomialResolutionTwistDualComplex
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Transpose of the native Čech differential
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

local notation "J" => ((m + 1 : ℕ) : ℤ)
local notation "H" => projectiveOrderedCechIntHomologyFunctor R m
local notation "C" => polynomialResolutionTwistCochainComplex
local notation "D" => polynomialResolutionTwistDualComplex

variable (P : FiniteGradedFreeResolution M len) (hLower : m + 2 ≤ lower)

set_option maxHeartbeats 1900000 in
theorem polynomialResolutionTwistCechPair_d (p : ℤ) (x : (H 0).obj ((D P).X p)) :
    polynomialResolutionTwistCechPair P hLower (p + 1) ((H 0).map ((D P).d p (p + 1)) x) =
      ((H J).map ((C P).d (-(p + 1)) (-p))).hom.dualMap (polynomialResolutionTwistCechPair P hLower p x) := by
  by_cases hp : 0 ≤ p
  · let i := p.toNat
    have h : (i : ℤ) = p := by dsimp [i]; omega
    have h' : ((i + 1 : ℕ) : ℤ) = p + 1 := by dsimp [i]; omega
    rw [polynomialResolutionTwistCechPair_eq P hLower h, polynomialResolutionTwistCechPair_eq P hLower h']
    -- Pass the terms directly: the kernel then compares syntactically equal composites.
    exact projectiveTwistCechPairTransport_adjoint
      (polynomialResolutionTwistComplementDegree_add P hLower (i + 1))
      (polynomialResolutionTwistComplementDegree_add P hLower i)
      (polynomialResolutionTwistCochainTermIso P (congrArg (fun z : ℤ => -z) h'))
      (polynomialResolutionTwistCochainTermIso P (congrArg (fun z : ℤ => -z) h))
      (polynomialResolutionTwistDualTermIso P hLower h') (polynomialResolutionTwistDualTermIso P hLower h)
      ((C P).d (-(p + 1)) (-p)) ((D P).d p (p + 1))
      (polynomialResolutionTwistEntry (P.differential i) (P.homogeneousBasis (i + 1)) (P.homogeneousBasis i))
      (polynomialResolutionTwistCochainTermIso_d P i (congrArg (fun z : ℤ => -z) h')
        (congrArg (fun z : ℤ => -z) h))
      (polynomialResolutionTwistDualTermIso_d P hLower h h') x
  · have _ : Subsingleton ((H 0).obj ((D P).X p)) :=
      ModuleCat.isZero_iff_subsingleton.mp (polynomialResolutionTwistDualCech_isZero_negative P p (by omega) 0)
    rw [Subsingleton.elim x 0]
    simp only [map_zero]

end QtSelection.Geometry.Canonical.ProjectiveSpace
