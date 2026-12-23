import QtSelection.Algebra.GradedMorphismPrecomposition
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistMultiplicationLaws

/-!
# The graded module of sections of projective twists

The degree-`d` piece consists of actual sheaf maps from the native
negative twist. Homogeneous polynomials act by precomposition with
multiplication between twists, and sheaf endomorphisms act by postcomposition.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory HomogeneousLocalization
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.GlueOfCocycle
open QtSelection.Algebra
open scoped DirectSum

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "T" => negativeTwistingSheaf R n

/-- Actual degree-`d` sections, expressed as maps out of the negative twist. -/
abbrev projectiveGradedSectionPiece
    (F : Scheme.Modules (projectiveSpace R n))
    (d : ℕ) :=
  T d ⟶ F

private theorem homogeneousRatioSection_one (j : Fin (n + 1)) :
    homogeneousRatioSection R n 0 (GradedMonoid.GOne.one (A := fun i ↦ 𝒜 i)) j = 1 := by
  rw [homogeneousRatioSection, ← map_one (Proj.awayToSection 𝒜 (MvPolynomial.X j)).hom]
  apply congrArg (Proj.awayToSection 𝒜 (MvPolynomial.X j)).hom
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, HomogeneousLocalization.val_one]
  change Localization.mk (1 : MvPolynomial (Fin (n + 1)) R)
    ⟨MvPolynomial.X j ^ (0 : ℕ), _⟩ = 1
  simp

private theorem negativeTwistMultiplication_one (d : ℕ) :
    negativeTwistMultiplication R n d 0 (GradedMonoid.GOne.one (A := fun i ↦ 𝒜 i)) = 𝟙 (T d) := by
  apply Scheme.Modules.hom_ext
  intro W
  ext x
  apply glue_ext (negativeTwistingCocycle R n d)
  intro j
  rw [negativeTwistMultiplication_glueComponent, homogeneousRatioSection_one, map_one, one_mul]
  rfl

variable {R n}
  {F : Scheme.Modules (projectiveSpace R n)}

local notation "H" => projectiveGradedSectionPiece R n F

private theorem homogeneousPolynomial_cast_val {i j : ℕ} (h : i = j) (p : 𝒜 i) :
    ((h ▸ p : 𝒜 j) : MvPolynomial (Fin (n + 1)) R) = p := by
  subst j
  rfl

private theorem twistHomogeneousProduct_comm {i j : ℕ} (p : 𝒜 i) (q : 𝒜 j) :
    twistHomogeneousProduct R n q p = (Nat.add_comm i j ▸ twistHomogeneousProduct R n p q) := by
  apply Subtype.ext
  rw [homogeneousPolynomial_cast_val]
  exact mul_comm _ _

local instance projectiveGradedPolynomialMonoid :
    GradedMonoid.GMonoid (fun i ↦ 𝒜 i) := SetLike.gMonoid 𝒜

private theorem negativeTwistMultiplicationAddHom_apply (d e : ℕ) (p : 𝒜 e) :
    negativeTwistMultiplicationAddHom R n d e p = negativeTwistMultiplication R n d e p := rfl

private theorem homogeneousPolynomial_gMul {i j : ℕ} (p : 𝒜 i) (q : 𝒜 j) :
    @GradedMonoid.GMul.mul ℕ (fun i ↦ 𝒜 i) _ GradedMonoid.GMonoid.toGMul i j p q =
      twistHomogeneousProduct R n p q := rfl

/-- The composition law in the form of the precomposition action. -/
private theorem negativeTwistMultiplicationAddHom_comp (d e f : ℕ) (p : 𝒜 e) (q : 𝒜 f) :
    gradedMorphismComp (negativeTwistMultiplicationAddHom R n (d + e) f q)
        (negativeTwistMultiplicationAddHom R n d e p) =
      gradedMorphismComp (gradedMorphismTransition T (Nat.add_assoc d e f))
        (negativeTwistMultiplicationAddHom R n d (e + f)
          (@GradedMonoid.GMul.mul ℕ (fun i ↦ 𝒜 i) _ GradedMonoid.GMonoid.toGMul e f p q)) := by
  unfold gradedMorphismComp
  rw [negativeTwistMultiplicationAddHom_apply, negativeTwistMultiplicationAddHom_apply,
    negativeTwistMultiplicationAddHom_apply, homogeneousPolynomial_gMul, gradedMorphismTransition]
  exact negativeTwistMultiplication_comp R n d e f p q

instance projectiveGradedSectionGmodule :
    DirectSum.Gmodule (fun i ↦ 𝒜 i) H :=
  gradedMorphismPrecompositionGmodule T (negativeTwistMultiplicationAddHom R n) F
    (negativeTwistMultiplication_one R n) negativeTwistMultiplicationAddHom_comp
    (twistHomogeneousProduct_comm (R := R) (n := n))

/-- The direct sum of the homogeneous projective section spaces. -/
abbrev ProjectiveGradedSections
    (F : Scheme.Modules (projectiveSpace R n)) :=
  ⨁ d, projectiveGradedSectionPiece R n F d

end QtSelection.Geometry.Canonical.ProjectiveSpace
