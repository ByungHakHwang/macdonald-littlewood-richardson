import QtSelection.Geometry.Canonical.ProjectiveGradedChartLocalization
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Actual chart evaluation of a polynomial module of projective sections
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
open QtSelection.Algebra ProjSpaceCech
open scoped DirectSum

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

set_option maxHeartbeats 2600000

attribute [local instance] MvPolynomial.gradedAlgebra GradedModule.acg GradedModule.modR
  GradedModule.Frac.setoid GradedModule.sec.instAddCommGroup GradedModule.sec.instModule

variable {R : Type u} [CommRing R] {m lower : ℕ}
  {F : Scheme.Modules (projectiveSpace R (m + 1))}

local notation "N" => (m + 1)
local notation "I" => Fin (m + 1 + 1)
local notation "S" => MvPolynomial I R
local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "P" => projectiveSpace R (m + 1)
local notation "U" => standardOpen R N
local notation "H" => projectiveGradedSectionPiece R N F

variable (M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower)

variable (f : @LinearMap (MvPolynomial (Fin (m + 1 + 1)) R) (MvPolynomial (Fin (m + 1 + 1)) R)
    inferInstance inferInstance (RingHom.id _) M.obj (⨁ d, projectiveGradedSectionPiece R (m + 1) F d)
    inferInstance inferInstance inferInstance (projectiveSectionPolynomialModule (R := R) (n := m + 1) (F := F)))
  (hf : ∀ d x, x ∈ M.grade d → f x ∈ projectiveGradedSectionGrade (R := R) (n := m + 1) (F := F) d)
  (i : Fin (m + 1 + 1))


private abbrev chartFrameScalarLaw :=
  @gradedChartFrameScalarLaw S Γ(P, U i) Γ(F, U i) M.obj _ (Submodule R S) _ _ 𝒜 MvPolynomial.gradedAlgebra H _
    (projectiveGradedSectionGmodule (R := R) (n := N) (F := F)) _ _ _ _
    (projectiveGradedChartFrameData (R := R) (m := m) (F := F) i) M.grade f
    (fun d x hx ↦ hf d x hx)

include hf in
/-- A genuine graded section map has the scalar law for chart evaluation. -/
theorem projectiveGradedChartScalarCompatibility_of_graded :
    ProjectiveGradedChartScalarCompatibility M f i :=
  @chartFrameScalarLaw R _ m lower F M f hf i
    (projectiveGradedChartEvaluateNatDegree (R := R) (m := m) (F := F) M f i)
    (fun e p ↦ homogeneousRatioSection R N e p i)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Evaluate the degree-zero fractions of a graded section map on a standard chart. -/
abbrev projectiveGradedChartEvaluation :=
  projectiveGradedChartEvaluationOfScalar M f i (projectiveGradedChartScalarCompatibility_of_graded M f hf i)

/-- Generating the chart section module gives surjectivity of the evaluation. -/
abbrev projectiveGradedChartEvaluation_surjective
    (hspan : Submodule.span Γ(P, U i)
      (Set.range fun p : Σ d : ℕ, M.grade d ↦ projectiveGradedChartEvaluateNatDegree M f i p.1 p.2.val) = ⊤) :=
  projectiveGradedChartEvaluationOfScalar_surjective M f i
    (projectiveGradedChartScalarCompatibility_of_graded M f hf i) hspan

end QtSelection.Geometry.Canonical.ProjectiveSpace
