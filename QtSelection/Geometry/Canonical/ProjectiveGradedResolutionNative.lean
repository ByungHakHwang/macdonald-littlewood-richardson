import QtSelection.Geometry.Canonical.ProjectiveGradedChartEvaluation
import QtSelection.Geometry.Canonical.ProjectiveGradedResolutionAction
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Native resolutions of equivariant graded projective sections

The homogeneous map supplies the geometric scalar law on every chart.
When the chart evaluations are bijective, it determines a native finite
resolution on which compatible endomorphisms lift.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u

set_option quotPrecheck false
set_option maxHeartbeats 400000

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {m lower len : ℕ}
  {F : Scheme.Modules (projectiveSpace R (m + 1))}
  {M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}
  (P : FiniteGradedFreeResolution M len)
  (f : M.obj →ₗ[MvPolynomial (Fin (m + 1 + 1)) R] ProjectiveGradedSections (R := R) (n := m + 1) F)
  (hf : ∀ d x, x ∈ M.grade d → f x ∈ projectiveGradedSectionGrade (R := R) (n := m + 1) (F := F) d)
  (hEval : ∀ i : Fin (m + 1 + 1), Function.Bijective (projectiveGradedChartEvaluation M f hf i))

local notation "X" => projectiveSpace R (m + 1)
local notation "ρ" => (projectiveGradedSectionActionData (R := R) (n := m + 1) (F := F)).action

/-- The model supplies the actual comparison with the native sheaf. -/
abbrev projectiveGradedResolutionTarget :=
  projectiveGradedResolutionTargetOfScalar P f (fun i ↦ projectiveGradedChartScalarCompatibility_of_graded M f hf i)
    hEval

variable [F.IsQuasicoherent]

/-- A compatible endomorphism lifts along the chosen finite resolution of the native sheaf. -/
theorem projectiveGradedResolution_liftEnd_chainMap (a : FiniteGradedModule.Hom M M) (φ : End F)
    (hφ : ∀ x, f (a.toLinearMap x) = ρ φ (f x)) :
    ∃ u : polynomialResolutionTwistComplex (m := m) P ⟶ polynomialResolutionTwistComplex (m := m) P,
      u ≫ (projectiveGradedResolutionTarget P f hf hEval).chainMap =
        (projectiveGradedResolutionTarget P f hf hEval).chainMap ≫ (ChainComplex.single₀ (X).Modules).map φ.asHom :=
  projectiveGradedResolution_liftEnd_chainMap_ofScalar P f
    (fun i ↦ projectiveGradedChartScalarCompatibility_of_graded M f hf i) hEval a φ hφ

end QtSelection.Geometry.Canonical.ProjectiveSpace
