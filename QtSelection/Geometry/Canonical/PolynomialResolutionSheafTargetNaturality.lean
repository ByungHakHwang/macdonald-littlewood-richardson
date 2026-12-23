import QtSelection.Geometry.Canonical.PolynomialResolutionSheafComparison
import QtSelection.Geometry.Canonical.PolynomialResolutionSheafTarget
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Naturality of native augmented polynomial resolutions
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory ProjSpaceCech
open AlgebraicCurves.Cohomology.Cech.Proofs
open OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace
open AlgebraicGeometry.Scheme.Modules

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u


attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] {m lower p q : ℕ}

local notation "I" => Fin (m + 1 + 1)
local notation "X" => projectiveSpace R (m + 1)
local notation "U[" i "]" => coordinateIntersection R (m + 1) {i}
local notation "FracModule[" D "]" => polynomialModuleForProj (R := R) (n := m + 1) (lower := lower) D
local notation "FracMap[" f "]" => polynomialModuleHomForProj (R := R) (n := m + 1) (lower := lower) f

variable {M N : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}
variable {P : FiniteGradedFreeResolution M p} {Q : FiniteGradedFreeResolution N q}
variable {D E : Scheme.Modules (projectiveSpace R (m + 1))}
variable {εP : polynomialResolutionTwistTerm (m := m) P 0 ⟶ D}
variable {εQ : polynomialResolutionTwistTerm (m := m) Q 0 ⟶ E}
variable [D.IsQuasicoherent] [E.IsQuasicoherent]

/-- A graded comparison compatible with the fraction action of a sheaf
morphism commutes with the whole native augmentation chain map. -/
theorem polynomialResolutionTwistComparison_target_naturality
    {f : FiniteGradedModule.Hom M N} (c : FiniteGradedFreeResolution.Comparison P Q f)
    (s : PolynomialResolutionSheafTarget (m := m) P εP)
    (t : PolynomialResolutionSheafTarget (m := m) Q εQ) (g : D ⟶ E)
    (hg : ∀ i : I, ∀ x : (FracModule[M]).sec {i},
      g.app (U[i]) (s.sectionEquiv i x) = t.sectionEquiv i ((FracMap[f]).secMap {i} x)) :
    polynomialResolutionTwistComparison (n := m) c ≫ t.chainMap =
      s.chainMap ≫ (ChainComplex.single₀ (X).Modules).map g := by
  apply (ChainComplex.toSingle₀Equiv _ _).injective
  apply Subtype.ext
  simp only [ChainComplex.toSingle₀Equiv_apply_coe, HomologicalComplex.comp_f,
    PolynomialResolutionSheafTarget.chainMap_f_zero, ChainComplex.single₀_map_f_zero]
  exact polynomialResolutionTwistComparison_augmentation_comm (n := m) c g εP εQ
    s.sectionEquiv t.sectionEquiv s.comm t.comm hg

end QtSelection.Geometry.Canonical.ProjectiveSpace
