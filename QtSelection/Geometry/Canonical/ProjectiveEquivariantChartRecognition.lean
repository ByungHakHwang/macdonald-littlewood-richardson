import QtSelection.Geometry.Canonical.ProjectiveFiniteSectionGenerators
import QtSelection.Geometry.Canonical.ProjectiveGradedChartInjectivity
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Standard chart recognition of finite projective section models
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open QtSelection.Algebra ProjSpaceCech
open scoped DirectSum

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

set_option maxHeartbeats 2400000

attribute [local instance] MvPolynomial.gradedAlgebra GradedModule.acg GradedModule.modR
  GradedModule.Frac.setoid GradedModule.sec.instAddCommGroup GradedModule.sec.instModule

variable {R : Type u} [CommRing R] {m lower : ℕ}
  {F : Scheme.Modules (projectiveSpace R (m + 1))}

local notation "N" => (m + 1)
local notation "I" => Fin (m + 1 + 1)
local notation "P" => projectiveSpace R (m + 1)
local notation "B" => (𝟙 (P) ≫ projectiveSpaceToSpec R N)

variable (g : ProjectiveFiniteSectionGenerators (R := R) (m := m) (F := F) lower)
  (M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower)
  (f : M.obj →ₗ[MvPolynomial (Fin (m + 1 + 1)) R] ProjectiveGradedSections (R := R) (n := m + 1) F)
  (hf : ∀ d x, x ∈ M.grade d → f x ∈ projectiveGradedSectionGrade (R := R) (n := m + 1) (F := F) d)
  (hinj : Function.Injective f)
  (hlift : ∀ j : g.index, ∃ x ∈ M.grade (g.degree j),
    f x = DirectSum.of (projectiveGradedSectionPiece R (m + 1) F) (g.degree j) (g.sectionMap j))

include hlift in
private theorem projectiveFiniteSectionModel_spans (i : I) :
    Submodule.span Γ(P, standardOpen R N i)
      (Set.range fun t : Σ d : ℕ, M.grade d ↦
        projectiveGradedChartEvaluateNatDegree M f i t.1 t.2.val) = ⊤ := by
  apply top_unique
  rw [← g.spans i]
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  obtain ⟨x, hx, h⟩ := hlift j
  refine ⟨⟨g.degree j, x, hx⟩, ?_⟩
  exact projectiveGradedChartEvaluateNatDegree_of_frame (R := R) (m := m) (F := F) M f i h

variable [F.IsQuasicoherent]

/-- The standard-chart fractions of an injective finite graded section model
with lifts of the chosen generators are the actual sheaf sections. -/
def projectiveFiniteEquivariantModelChartEquiv (i : I) :
    (polynomialModuleForProj (n := N) M).sec {i} ≃ₗ[R]
      sectionModuleOverBase B F (standardOpen R N i) :=
  LinearEquiv.ofBijective (projectiveGradedChartEvaluation M f hf i)
    ⟨projectiveGradedChartEvaluation_injective M f hf i hinj,
      projectiveGradedChartEvaluation_surjective M f hf i
        (projectiveFiniteSectionModel_spans g M f hlift i)⟩

end QtSelection.Geometry.Canonical.ProjectiveSpace
