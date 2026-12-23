import QtSelection.Algebra.GradedDirectSumModule
import QtSelection.Geometry.Canonical.ProjectiveGradedSections
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# The polynomial grading on projective sections
-/

noncomputable section

open AlgebraicGeometry CategoryTheory QtSelection.Algebra
open scoped DirectSum

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u


attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {n : ℕ}
  {F : Scheme.Modules (projectiveSpace R n)}

local notation "H" => projectiveGradedSectionPiece R n F
local notation "S" => MvPolynomial (Fin (n + 1)) R
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

attribute [local instance] projectiveGradedPolynomialMonoid

/-- The polynomial action recovered from homogeneous multiplication. -/
abbrev projectiveSectionPolynomialModule :
    Module S (ProjectiveGradedSections (R := R) (n := n) F) :=
  @externalGradedModule S _ _ _ _ 𝒜 MvPolynomial.gradedAlgebra H _
    (projectiveGradedSectionGmodule (R := R) (n := n) (F := F))

attribute [instance] projectiveSectionPolynomialModule

/-- The internal degree pieces are the images of each individual summand. -/
abbrev projectiveGradedSectionGrade (d : ℕ) := externalGradedModuleGrade H d

instance projectiveGradedSectionDecomposition : DirectSum.Decomposition
    (projectiveGradedSectionGrade (F := F)) :=
  externalGradedModuleDecomposition H

abbrev projectiveGradedSectionGradedSMul :=
  @externalGradedModuleGrade_smul S _ _ _ _ 𝒜 MvPolynomial.gradedAlgebra H _
    (projectiveGradedSectionGmodule (R := R) (n := n) (F := F))

attribute [instance] projectiveGradedSectionGradedSMul

end QtSelection.Geometry.Canonical.ProjectiveSpace
