import QtSelection.Geometry.Canonical.ProjectiveEquivariantChartRecognition
import QtSelection.Geometry.Canonical.ProjectiveFiniteEquivariantModel
import QtSelection.Geometry.Canonical.ProjectiveGradedResolutionNative
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Finite projective twist resolutions with coefficient endomorphisms
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory
open QtSelection.Algebra
open scoped DirectSum

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 600000

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {m lower : ℕ}

local notation "I" => Fin (m + 1 + 1)
local notation "X" => projectiveSpace R (m + 1)

section Model

variable {F : Scheme.Modules
    (projectiveSpace R (m + 1))}
  [F.IsQuasicoherent]
  (g : ProjectiveFiniteSectionGenerators (R := R) (m := m) (F := F) lower)
  (M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower)
  (f : M.obj →ₗ[MvPolynomial (Fin (m + 1 + 1)) R] ProjectiveGradedSections (R := R) (n := m + 1) F)
  (hf : ∀ d x, x ∈ M.grade d → f x ∈ projectiveGradedSectionGrade (R := R) (n := m + 1) (F := F) d)
  (hinj : Function.Injective f)
  (hlift : ∀ j : g.index, ∃ x ∈ M.grade (g.degree j),
    f x = DirectSum.of (projectiveGradedSectionPiece R (m + 1) F) (g.degree j) (g.sectionMap j))

include g hinj hlift in
private theorem finiteEquivariantModelChartEvaluation_bijective (i : I) :
    Function.Bijective (projectiveGradedChartEvaluation M f hf i) :=
  (projectiveFiniteEquivariantModelChartEquiv g M f hf hinj hlift i).bijective

variable {length : ℕ} {A : Type u} [CommRing A]
  (ρ : A →+* End F) (c : A → FiniteGradedModule.Hom M M)
  (hComm : ∀ a x, f ((c a).toLinearMap x) =
    (projectiveGradedSectionActionData (R := R) (n := m + 1) (F := F)).action (ρ a) (f x))

include g hf hinj hlift c hComm in
/-- The native resolution of a finite equivariant section model resolves
the actual sheaf, with its degree-zero augmentation. Each coefficient acts
on it by a chain map compatible with its genuine action on the sheaf. -/
theorem exists_projectiveFiniteEquivariantResolutionTarget
    (Q : FiniteGradedFreeResolution M length) :
    ∃ target : PolynomialResolutionSheafTarget Q (projectiveGradedResolutionAugmentation Q f),
      ∀ a : A, ∃ u : polynomialResolutionTwistComplex (m := m) Q ⟶ polynomialResolutionTwistComplex (m := m) Q,
        u ≫ target.chainMap = target.chainMap ≫ (ChainComplex.single₀ (X).Modules).map (ρ a).asHom :=
  ⟨projectiveGradedResolutionTarget Q f hf (finiteEquivariantModelChartEvaluation_bijective g M f hf hinj hlift),
    fun a ↦ projectiveGradedResolution_liftEnd_chainMap Q f hf
      (finiteEquivariantModelChartEvaluation_bijective g M f hf hinj hlift) (c a) (ρ a) (hComm a)⟩

end Model

end QtSelection.Geometry.Canonical.ProjectiveSpace
