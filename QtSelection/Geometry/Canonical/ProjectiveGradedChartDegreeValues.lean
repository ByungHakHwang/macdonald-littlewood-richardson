import QtSelection.Algebra.FiniteGradedFreeResolution
import QtSelection.Algebra.HomogeneousPolynomialGrading
import QtSelection.Geometry.Canonical.ProjectiveGradedSectionEvaluation
import QtSelection.Geometry.Canonical.ProjectiveGradedSectionModule
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Degree-wise evaluation of projective section polynomials
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace QtSelection.Algebra
open AlgebraicGeometry.Scheme.Modules
open scoped DirectSum

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

set_option maxHeartbeats 400000

attribute [local instance] MvPolynomial.gradedAlgebra

private def degreeValue {Q V : Type u} {J : ℕ → Type u} [∀ d, AddCommMonoid (J d)]
    (f : Q → ⨁ d, J d) (d : ℕ) (e : J d → V) (x : Q) : V :=
  e ((f x) d)

private theorem degreeValue_of {Q V : Type u} {J : ℕ → Type u} [∀ d, AddCommMonoid (J d)]
    (f : Q → ⨁ d, J d) {d : ℕ} (e : J d → V) {x : Q} {s : J d}
    (h : f x = DirectSum.of J d s) : degreeValue f d e x = e s := by
  rw [degreeValue, h, DirectSum.of_eq_same]

private theorem degreeValue_add {Q V : Type u} {J : ℕ → Type u}
    [AddCommMonoid Q] [AddCommMonoid V] [∀ d, AddCommMonoid (J d)]
    (f : Q →+ ⨁ d, J d) (d : ℕ) (ev : J d →+ V) (x y : Q) :
    degreeValue f.toFun d ev.toFun (x + y) =
      degreeValue f.toFun d ev.toFun x + degreeValue f.toFun d ev.toFun y := by
  change ev (f (x + y) d) = ev (f x d) + ev (f y d)
  rw [f.map_add, DFinsupp.add_apply, ev.map_add]

variable {R : Type u} [CommRing R] {m lower : ℕ}
  {F : Scheme.Modules (projectiveSpace R (m + 1))}

local notation "U" => standardOpen R (m + 1)
local notation "H" => projectiveGradedSectionPiece R (m + 1) F
local notation "evalH" => projectiveGradedSectionEval (R := R) (m := m) (F := F)

variable (M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower)

variable [Module (MvPolynomial (Fin (m + 1 + 1)) R) (ProjectiveGradedSections (R := R) (n := m + 1) F)]
  (f : M.obj →ₗ[MvPolynomial (Fin (m + 1 + 1)) R] ProjectiveGradedSections (R := R) (n := m + 1) F)
  (i : Fin (m + 1 + 1))

/-- Evaluate the degree-`d` component of the image of a numerator. -/
abbrev projectiveGradedChartEvaluateNatDegree (d : ℕ) (x : M.obj) :=
  @degreeValue M.obj Γ(F, U i) H _ f.toFun d (evalH i d).toFun x

/-- A pure homogeneous summand evaluates to its actual frame value. -/
abbrev projectiveGradedChartEvaluateNatDegree_of_frame {d : ℕ} {x : M.obj} {s : H d}
    (hx : f x = DirectSum.of H d s) :=
  @degreeValue_of M.obj Γ(F, U i) H _ f.toFun d (evalH i d).toFun x s hx

/-- Taking the degree coefficient commutes with addition of numerator images. -/
abbrev projectiveGradedChartEvaluateNatDegree_add (d : ℕ) (x y : M.obj) :=
  @degreeValue_add M.obj Γ(F, U i) H _ _ _ f.toAddMonoidHom d (evalH i d) x y

end QtSelection.Geometry.Canonical.ProjectiveSpace
