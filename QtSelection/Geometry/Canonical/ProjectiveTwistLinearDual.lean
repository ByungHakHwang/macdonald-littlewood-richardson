import Mathlib.LinearAlgebra.Dual.Lemmas
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistMatrixDuality

/-!
# The reflected dual of projective twist cohomology

Complementary actual global sections are the linear duals of the top
cohomology groups of sufficiently negative twists. Transposed polynomial
matrices are ordinary dual maps with these coordinates.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace Scheme.Modules
open QtSelection.Geometry.Canonical.ProjectiveCech

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u i j
variable (R : Type u) [CommRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "N" => (m + 1)
local notation "K" => (m + 1 + 1)
local notation "P" => projectiveSpace R (m + 1)
local notation "S" => (𝟙 P) ≫ projectiveSpaceToSpec R N

local notation "Cover" => stdCoverPullback (𝟙 P)
set_option quotPrecheck false in
local notation:max "Top" t:max => (negativeTwistingSectionPresheaf R (m + 1) t).HSucc (Cover) m
local notation:max "Global" t:max => sectionModuleOverBase (S) (positiveTwistingSheaf R (m + 1) t) ⊤

/-- The monomial basis of the actual global section module. -/
def projectivePositiveGlobalBasis (e : ℕ) : Module.Basis (PolynomialExponent K (e : ℤ)) R (Global e) :=
  Finsupp.basisSingleOne.map ((negativeTwistPolynomialEquiv R N e).trans
    (actualPositiveTwistGlobalSectionsEquiv R m e).symm)

private theorem projectivePositiveGlobal_finite (e : ℕ) : Module.Finite R (Global e) :=
  Module.Finite.of_basis (projectivePositiveGlobalBasis R m e)

private theorem projectivePositiveGlobal_free (e : ℕ) : Module.Free R (Global e) :=
  Module.Free.of_basis (projectivePositiveGlobalBasis R m e)

variable {I : Type i} {J : Type j} [Fintype I] [Fintype J]

set_option maxHeartbeats 1600000 in
/-- The positive global sections give the reflected dual of the actual
top groups of the negative twists. -/
def projectiveTwistFamilyToTopDual (a e : I → ℕ) (ha : ∀ i, a i = K + e i) :
    (∀ i, Global (e i)) ≃ₗ[R] Module.Dual R (∀ i, Top (a i)) := by
  let _ : ∀ i, Module.Finite R (Global (e i)) := fun i => projectivePositiveGlobal_finite R m (e i)
  let _ : ∀ i, Module.Free R (Global (e i)) := fun i => projectivePositiveGlobal_free R m (e i)
  exact (Module.evalEquiv R (∀ i, Global (e i))).trans
    (projectiveTwistFamilyDualEquiv R m a e ha).dualMap

@[simp] theorem projectiveTwistFamilyToTopDual_apply (a e : I → ℕ)
    (ha : ∀ i, a i = K + e i) (s : ∀ i, Global (e i)) (x : ∀ i, Top (a i)) :
    projectiveTwistFamilyToTopDual R m a e ha s x = projectiveTwistFamilyDualEquiv R m a e ha x s := rfl

set_option maxHeartbeats 1200000 in
/-- The matrix on the complementary global sections is the linear dual
map of the matrix on the top cohomology. -/
theorem projectiveTwistFamilyToTopDual_matrix_natural {a e₁ : I → ℕ} {b e₂ : J → ℕ}
    (ha : ∀ i, a i = K + e₁ i) (hb : ∀ j, b j = K + e₂ j)
    (p : ∀ j i, ProjectiveTwistMatrixEntry R m (a i) (b j))
    (s : ∀ j, Global (e₂ j)) :
    projectiveTwistFamilyToTopDual R m a e₁ ha (projectiveTwistMatrixGlobal R m ha hb p s) =
      (projectiveTwistMatrixTop R m a b p).dualMap (projectiveTwistFamilyToTopDual R m b e₂ hb s) := by
  apply LinearMap.ext
  intro x
  have h := congrArg (fun f : Module.Dual R (∀ j, Global (e₂ j)) => f s)
    (projectiveTwistFamilyDualEquiv_matrix_natural R m ha hb p x)
  exact h.symm

set_option maxHeartbeats 1600000 in
/-- The top cohomology terms of finite negative-twist families are finite
free over the base ring. -/
theorem projectiveTwistTopFamily_finite_free (a e : I → ℕ) (ha : ∀ i, a i = K + e i) :
    Module.Finite R (∀ i, Top (a i)) ∧ Module.Free R (∀ i, Top (a i)) := by
  let _ : ∀ i, Module.Finite R (Global (e i)) := fun i => projectivePositiveGlobal_finite R m (e i)
  let _ : ∀ i, Module.Free R (Global (e i)) := fun i => projectivePositiveGlobal_free R m (e i)
  let e' := projectiveTwistFamilyDualEquiv R m a e ha
  exact ⟨Module.Finite.of_surjective e'.symm.toLinearMap e'.symm.surjective,
    Module.Free.of_equiv e'.symm⟩

end QtSelection.Geometry.Canonical.ProjectiveSpace
