import QtSelection.Algebra.FiniteGradedShiftedMatrix
import QtSelection.Geometry.Canonical.PolynomialResolutionSheafSections
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# The graded module map underlying a projective presentation
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjSpaceCech
open AlgebraicGeometry.ProjSpace Scheme.Modules Scheme.Modules.GlueOfCocycle

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u


variable {R : Type u} [CommRing R] {m lower r s : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial (Fin (m + 1 + 1)) R
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) R
local notation "G" => polynomialHomogeneousGrade R (Fin (m + 1 + 1))

/-- The polynomial underlying a matrix entry of projective twists. -/
def projectiveTwistMatrixEntryPolynomial {a b : ℕ} (p : ProjectiveTwistMatrixEntry R m a b) : A :=
  match p with
  | .zero => 0
  | .polynomial _ _ q => q.val

private theorem projectiveTwistMatrixEntryPolynomial_mem {a b : ℕ}
    (p : ProjectiveTwistMatrixEntry R m b a) :
    projectiveTwistMatrixEntryPolynomial p ∈ G (b - a) := by
  rcases p with _ | ⟨e, h, q⟩
  · exact (G _).zero_mem
  · have he : b - a = e := by omega
    rw [he]
    exact q.property

private theorem projectiveTwistMatrixEntryPolynomial_eq_fraction_value {a b : ℕ}
    (p : ProjectiveTwistMatrixEntry R m a b) :
    projectiveTwistMatrixEntryPolynomial p =
      (projectiveTwistMatrixEntryFractionHom p).toLinearMap (1 : A) := by
  rcases p with _ | ⟨e, h, q⟩
  · exact (projectiveTwistMatrixEntryFractionHom_zero_apply _).symm
  · rw [projectiveTwistMatrixEntryFractionHom_polynomial_apply, mul_one]
    rfl

private theorem negativeTwistMultiplication_zero (b e : ℕ) :
    negativeTwistMultiplication R (m + 1) b e (0 : 𝒜 e) = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  change (negativeTwistMultiplication R (m + 1) b e (0 : 𝒜 e)).app U x = 0
  apply glue_ext (negativeTwistingCocycle R (m + 1) b)
  intro i
  change glueComponent (negativeTwistingCocycle R (m + 1) b) U i
      (negativeTwistMultiplicationSections R (m + 1) b e 0 U x) = _
  dsimp only [negativeTwistMultiplicationSections, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [glueComponent_glueMk, homogeneousRatioSection_zero, map_zero, zero_mul, map_zero]

private theorem projectiveTwistMatrixEntrySheaf_eq_of_polynomial_eq {a b : ℕ}
    {p q : ProjectiveTwistMatrixEntry R m a b}
    (h : projectiveTwistMatrixEntryPolynomial p = projectiveTwistMatrixEntryPolynomial q) :
    projectiveTwistMatrixEntrySheaf R m p = projectiveTwistMatrixEntrySheaf R m q := by
  rcases p with _ | ⟨d, hd, p⟩ <;> rcases q with _ | ⟨e, he, q⟩
  · rfl
  · subst a
    have hq : q = 0 := Subtype.ext h.symm
    subst q
    exact (negativeTwistMultiplication_zero (R := R) (m := m) b e).symm
  · subst a
    have hp : p = 0 := Subtype.ext h
    subst p
    exact negativeTwistMultiplication_zero (R := R) (m := m) b d
  · have hde : d = e := by omega
    subst e
    have hpq : p = q := Subtype.ext h
    subst q
    rfl

variable (a : Fin r → ℕ) (b : Fin s → ℕ)
  (ha : ∀ i, lower ≤ a i) (hb : ∀ j, lower ≤ b j)
  (hab : ∀ i j, a i ≤ b j)
  (p : ∀ i j, ProjectiveTwistMatrixEntry R m (b j) (a i))

local notation "Q₀" => FiniteGradedModule.shiftedFreeModule (ringGrade := G) a ha
local notation "Q₁" => FiniteGradedModule.shiftedFreeModule (ringGrade := G) b hb
local notation "B₀" => FiniteGradedModule.shiftedFreeModuleBasis (ringGrade := G) a ha
local notation "B₁" => FiniteGradedModule.shiftedFreeModuleBasis (ringGrade := G) b hb

/-- The graded polynomial map between shifted free modules associated to
the presentation matrix. -/
def projectivePresentationGradedMap : FiniteGradedModule.Hom Q₁ Q₀ :=
  FiniteGradedModule.shiftedMatrixHom a b ha hb (fun i j => projectiveTwistMatrixEntryPolynomial (p i j))
    hab (fun i j => projectiveTwistMatrixEntryPolynomial_mem (p i j))

local notation "f" => projectivePresentationGradedMap a b ha hb hab p

/-- The actual projective twist map of this graded map is the given
matrix of sheaf morphisms, including zero entries. -/
theorem projectivePresentationGradedMap_twistSheafMap :
    polynomialResolutionTwistSheafMap (f) (B₁) (B₀) =
      projectiveTwistSheafMatrixMap R m b a p := by
  refine congrArg (finiteSheafMatrixMap
    (fun j : Fin s => negativeTwistingSheaf R (m + 1) (b j))
    (fun i : Fin r => negativeTwistingSheaf R (m + 1) (a i))) ?_
  funext i j
  apply projectiveTwistMatrixEntrySheaf_eq_of_polynomial_eq
  rw [projectiveTwistMatrixEntryPolynomial_eq_fraction_value,
    polynomialResolutionTwistEntry_fraction_apply, mul_one]
  exact congrFun (congrFun (FiniteGradedModule.shiftedMatrixHom_toMatrix
    a b ha hb (fun i j => projectiveTwistMatrixEntryPolynomial (p i j)) hab
      (fun i j => projectiveTwistMatrixEntryPolynomial_mem (p i j))) i) j

end QtSelection.Geometry.Canonical.ProjectiveSpace
