import QtSelection.Geometry.Canonical.PolynomialResolutionTwistCechIso
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistMorphism

/-!
# Naturality of the actual projective Čech pairing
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
local notation "H" => projectiveOrderedCechIntHomologyFunctor R m
local notation "D" => polynomialResolutionTwistDualComplex

variable (P : FiniteGradedFreeResolution M len) (hLower : m + 2 ≤ lower)

set_option maxHeartbeats 1900000 in
private theorem twistCechPair_map {P' : FiniteGradedFreeResolution M' len'}
    (g : polynomialResolutionTwistComplex P ⟶ polynomialResolutionTwistComplex P')
    (p : ℤ) (x : (H 0).obj ((D P').X p)) :
    polynomialResolutionTwistCechPair P hLower p ((H 0).map ((polynomialResolutionTwistDualMap P g).f p) x) =
      ((H J).map ((polynomialResolutionTwistCochainMap P g).f (-p))).hom.dualMap
        (polynomialResolutionTwistCechPair P' hLower p x) := by
  by_cases hp : 0 ≤ p
  · let i := p.toNat
    have h : (i : ℤ) = p := by dsimp [i]; omega
    rw [polynomialResolutionTwistCechPair_eq P hLower h, polynomialResolutionTwistCechPair_eq P' hLower h]
    obtain ⟨A, hA⟩ := projectiveTwistSheafMatrixMap_surjective R m (P.homogeneousBasis i).degree
      (P'.homogeneousBasis i).degree (g.f i)
    have hA' : g.f i = projectiveTwistSheafMatrixMap R m (P.homogeneousBasis i).degree
        (P'.homogeneousBasis i).degree A := hA.symm
    -- Pass the terms directly: the kernel then compares syntactically equal composites.
    have hNeg : (polynomialResolutionTwistCochainMap P g).f (-p) ≫
          (polynomialResolutionTwistCochainTermIso P' (congrArg (fun z : ℤ => -z) h)).hom =
        (polynomialResolutionTwistCochainTermIso P (congrArg (fun z : ℤ => -z) h)).hom ≫
          projectiveTwistSheafMatrixMap R m (P.homogeneousBasis i).degree
            (P'.homogeneousBasis i).degree A :=
      (polynomialResolutionTwistCochainTermIso_map P g (congrArg (fun z : ℤ => -z) h)).trans
        (congrArg (fun v => (polynomialResolutionTwistCochainTermIso P
          (congrArg (fun z : ℤ => -z) h)).hom ≫ v) hA')
    exact projectiveTwistCechPairTransport_adjoint (polynomialResolutionTwistComplementDegree_add P hLower i)
      (polynomialResolutionTwistComplementDegree_add P' hLower i)
      (polynomialResolutionTwistCochainTermIso P (congrArg (fun z : ℤ => -z) h))
      (polynomialResolutionTwistCochainTermIso P' (congrArg (fun z : ℤ => -z) h))
      (polynomialResolutionTwistDualTermIso P hLower h) (polynomialResolutionTwistDualTermIso P' hLower h)
      ((polynomialResolutionTwistCochainMap P g).f (-p)) ((polynomialResolutionTwistDualMap P g).f p) A
      hNeg (polynomialResolutionTwistDualTermIso_map_matrix P hLower g h A hA') x
  · have _ : Subsingleton ((H 0).obj ((D P').X p)) :=
      ModuleCat.isZero_iff_subsingleton.mp (polynomialResolutionTwistDualCech_isZero_negative P' p (by omega) 0)
    rw [Subsingleton.elim x 0]
    simp only [map_zero]

/-- The native projective twist pairing is natural under a cochain resolution comparison and
under the reflected canonical precomposition map that it induces. -/
theorem polynomialResolutionTwistCechDualIso_naturality {P' : FiniteGradedFreeResolution M' len'}
    (g : polynomialResolutionTwistComplex P ⟶ polynomialResolutionTwistComplex P') :
    bicomplexColumnCohomologyMap
        (orderedSchemeCechBicomplexMap F (Cover).U (polynomialResolutionTwistDualMap P g)) 0 ≫
        (polynomialResolutionTwistCechDualIso P hLower).hom =
      (polynomialResolutionTwistCechDualIso P' hLower).hom ≫ cochainLinearDualMap
        (bicomplexColumnCohomologyMap
          (orderedSchemeCechBicomplexMap F (Cover).U (polynomialResolutionTwistCochainMap P g)) J) :=
  cochainLinearDualIso_of_adjoint_naturality _ _ _ _ _ _ (twistCechPair_map P hLower g)

end QtSelection.Geometry.Canonical.ProjectiveSpace
