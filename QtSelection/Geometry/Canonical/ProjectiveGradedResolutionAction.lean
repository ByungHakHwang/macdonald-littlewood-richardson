import QtSelection.Geometry.Canonical.PolynomialResolutionSheafTargetNaturality
import QtSelection.Geometry.Canonical.ProjectiveGradedChartNaturality
import QtSelection.Geometry.Canonical.ProjectiveGradedResolutionTarget
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Native lifts of endomorphisms of graded projective section models
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite ProjSpaceCech
open AlgebraicCurves.Cohomology.Cech.Proofs
open OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.Scheme.Modules

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u

set_option quotPrecheck false
set_option maxHeartbeats 1500000

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {m lower len : ℕ}

local notation "N" => (m + 1)
local notation "X" => projectiveSpace R (m + 1)
local notation "W[" i "]" => coordinateIntersection R N {i}
local notation "h[" i "]" => coordinateIntersection_le_standardOpen R N (Finset.mem_singleton_self i)

variable {F : Scheme.Modules (projectiveSpace R (m + 1))}

local notation "ρ" => (projectiveGradedSectionActionData (R := R) (n := N) (F := F)).action

variable {M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}
variable (P : FiniteGradedFreeResolution M len)

variable (f : M.obj →ₗ[MvPolynomial (Fin (m + 1 + 1)) R] ProjectiveGradedSections (R := R) (n := m + 1) F)
  (hProd : ∀ i : Fin (m + 1 + 1), ProjectiveGradedChartScalarCompatibility M f i)

variable (hEval : ∀ i : Fin (m + 1 + 1), Function.Bijective (projectiveGradedChartEvaluationOfScalar M f i (hProd i)))

variable [F.IsQuasicoherent]

/-- A compatible graded endomorphism lifts through the whole native
augmentation chain map into the original sheaf. -/
theorem projectiveGradedResolution_liftEnd_chainMap_ofScalar (a : FiniteGradedModule.Hom M M) (φ : End F)
    (hφ : ∀ x, f (a.toLinearMap x) = ρ φ (f x)) :
    ∃ u : polynomialResolutionTwistComplex (m := m) P ⟶ polynomialResolutionTwistComplex (m := m) P,
      u ≫ (projectiveGradedResolutionTargetOfScalar P f hProd hEval).chainMap =
        (projectiveGradedResolutionTargetOfScalar P f hProd hEval).chainMap ≫ (ChainComplex.single₀ (X).Modules).map φ.asHom := by
  let : GradedRing (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) := {}
  let comparison := P.liftComparison P a
  let target := projectiveGradedResolutionTargetOfScalar P f hProd hEval
  refine ⟨polynomialResolutionTwistComparison (n := m) comparison, ?_⟩
  apply polynomialResolutionTwistComparison_target_naturality (m := m) comparison target target φ.asHom
  intro i x
  change φ.asHom.val.app (op (W[i]))
      (F.presheaf.map (homOfLE (h[i])).op (projectiveGradedChartEvaluationOfScalar M f i (hProd i) x)) =
    F.presheaf.map (homOfLE (h[i])).op
      (projectiveGradedChartEvaluationOfScalar M f i (hProd i) ((polynomialModuleHomForProj (n := N) a).secMap {i} x))
  have hNat := projectiveGradedChartEvaluationOfScalar_postcompose M f i (hProd i) a φ hφ x
  have hRes := PresheafOfModules.naturality_apply φ.asHom.val (homOfLE (h[i])).op
    (projectiveGradedChartEvaluationOfScalar M f i (hProd i) x)
  exact hRes.trans ((congrArg (F.presheaf.map (homOfLE (h[i])).op) hNat).symm)

end QtSelection.Geometry.Canonical.ProjectiveSpace
