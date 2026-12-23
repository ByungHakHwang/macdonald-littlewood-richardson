import QtSelection.Geometry.Canonical.GradedFractionExactness
import QtSelection.Geometry.Canonical.ProjectiveGradedChartLocalization
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Composing graded maps before projective chart evaluation
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite ProjSpaceCech
open scoped DirectSum

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u

set_option maxHeartbeats 1000000

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {m lower : ℕ}

local notation "I" => Fin (m + 1 + 1)
variable {F : Scheme.Modules (projectiveSpace R (m + 1))}

variable (M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower)
  (f : M.obj →ₗ[MvPolynomial (Fin (m + 1 + 1)) R] ProjectiveGradedSections (R := R) (n := m + 1) F)

/-- Evaluating a localized map into the graded section model agrees with
evaluating the original composite into graded sections. -/
theorem projectiveGradedChartEvaluationOfScalar_comp (i : I)
    (hProduct : ProjectiveGradedChartScalarCompatibility M f i)
    {M₀ : FiniteGradedModule (polynomialHomogeneousGrade R I) lower}
    (a : FiniteGradedModule.Hom M₀ M)
    (hProduct₀ : ProjectiveGradedChartScalarCompatibility M₀ (f.comp a.toLinearMap) i)
    (x : (polynomialModuleForProj (R := R) (n := m + 1) (lower := lower) M₀).sec {i}) :
    projectiveGradedChartEvaluationOfScalar M f i hProduct
        ((polynomialModuleHomForProj (R := R) (n := m + 1) (lower := lower) a).secMap {i} x) =
      projectiveGradedChartEvaluationOfScalar M₀ (f.comp a.toLinearMap) i hProduct₀ x := by
  obtain ⟨q⟩ := x
  let d : ℕ := ∑ j, q.denExp j
  have hd : (∑ j, (q.denExp j : ℤ)) = (d : ℤ) := by
    dsimp only [d]
    exact (Nat.cast_sum _ _).symm
  let a' := polynomialModuleHomForProj (R := R) (n := m + 1) (lower := lower) a
  change projectiveGradedChartEvaluationOfScalar M f i hProduct (a'.secMap {i}
    (GradedModule.sec.mk _ {i} q)) =
      projectiveGradedChartEvaluationOfScalar M₀ (f.comp a.toLinearMap) i hProduct₀ (GradedModule.sec.mk _ {i} q)
  rw [GradedModule.Hom.secMap_mk,
    projectiveGradedChartEvaluationOfScalar_of_fraction_degree M f i hProduct _ d hd,
    projectiveGradedChartEvaluationOfScalar_of_fraction_degree M₀ (f.comp a.toLinearMap) i hProduct₀ q d hd]
  rfl

end QtSelection.Geometry.Canonical.ProjectiveSpace
