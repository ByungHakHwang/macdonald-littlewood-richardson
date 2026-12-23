import QtSelection.Geometry.Canonical.ProjectiveGradedChartEvaluation
import QtSelection.Geometry.Canonical.ProjectiveGradedChartLocalizationInjectivity
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Injectivity of actual projective chart evaluation
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace
open QtSelection.Algebra ProjSpaceCech

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 240000

attribute [local instance] MvPolynomial.gradedAlgebra GradedModule.acg GradedModule.modR
  GradedModule.Frac.setoid GradedModule.sec.instAddCommGroup GradedModule.sec.instModule

variable {R : Type u} [CommRing R] {m lower : ℕ}
  {F : Scheme.Modules (projectiveSpace R (m + 1))}
  [F.IsQuasicoherent]
  (M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower)
  (f : M.obj →ₗ[MvPolynomial (Fin (m + 1 + 1)) R] ProjectiveGradedSections (R := R) (n := m + 1) F)
  (hf : ∀ d x, x ∈ M.grade d → f x ∈ projectiveGradedSectionGrade (R := R) (n := m + 1) (F := F) d)
  (i : Fin (m + 1 + 1))

/-- The chart evaluation of an injective graded section map is injective. -/
theorem projectiveGradedChartEvaluation_injective (hinj : Function.Injective f) :
    Function.Injective (projectiveGradedChartEvaluation M f hf i) :=
  projectiveGradedChartEvaluationOfScalar_injective M f i
    (projectiveGradedChartScalarCompatibility_of_graded M f hf i) hf hinj

end QtSelection.Geometry.Canonical.ProjectiveSpace
