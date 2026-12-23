import QtSelection.Geometry.Canonical.ProjectivePositiveCechMatrix
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistLinearDual

/-!
# Pairing Čech cohomology of complementary twist families

For a finite family of sufficiently negative twists, the native top
Čech cohomology is projective and dual to degree-zero cohomology of the
complementary family. A sheaf matrix and its complementary transpose
induce adjoint maps on these Čech groups.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory
open HomologicalComplex QtSelection.Geometry.Cohomology QtSelection.Geometry.Canonical.ProjectiveCech
open Scheme.Modules

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u

variable (R : Type u) [CommRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "N" => (m + 1)
local notation "K" => (m + 1 + 1)
local notation "P" => projectiveSpace R (m + 1)
local notation "Cover" => stdCoverPullback (𝟙 P)
set_option quotPrecheck false in
local notation:max "Top" t:max => (negativeTwistingSectionPresheaf R (m + 1) t).HSucc (Cover) m
local notation "H" => projectiveOrderedCechIntHomologyFunctor R m

variable {I J : Type} [Fintype I] [Fintype J]

/-- Native top cohomology coordinates for a finite sum of negative twists. -/
def projectiveNegativeCechIntBiproductTopEquiv (a : I → ℕ) :
    ((H ((N : ℕ) : ℤ)).obj (projectiveTwistSheafBiproduct R m a)) ≃ₗ[R] (∀ i, Top (a i)) :=
  (finiteSheafBiproductFunctorIso (H ((N : ℕ) : ℤ)) _).toLinearEquiv.trans
    (LinearEquiv.piCongrRight fun i => (projectiveNegativeCechIntTopIso R m (a i)).toLinearEquiv)

set_option maxHeartbeats 1100000 in
/-- Actual top Čech cohomology carries a sheaf map to the homogeneous matrix on top classes. -/
theorem projectiveNegativeCechIntBiproductTopEquiv_matrix
    (a : I → ℕ) (b : J → ℕ) (p : ∀ j i, ProjectiveTwistMatrixEntry R m (a i) (b j))
    (x : (projectiveOrderedCechIntHomologyFunctor R m ((N : ℕ) : ℤ)).obj (projectiveTwistSheafBiproduct R m a)) :
    projectiveNegativeCechIntBiproductTopEquiv R m b
        ((projectiveOrderedCechIntHomologyFunctor R m ((N : ℕ) : ℤ)).map
          (projectiveTwistSheafMatrixMap R m a b p) x) =
      projectiveTwistMatrixTop R m a b p (projectiveNegativeCechIntBiproductTopEquiv R m a x) := by
  funext j
  rw [projectiveTwistMatrixTop, QtSelection.finiteDependentMatrixMap_apply]
  let F := projectiveOrderedCechIntHomologyFunctor R m ((N : ℕ) : ℤ)
  let z := (finiteSheafBiproductFunctorIso F (fun i => negativeTwistingSheaf R N (a i))).hom x
  change (projectiveNegativeCechIntTopIso R m (b j)).hom
      ((finiteSheafBiproductFunctorIso F (fun j => negativeTwistingSheaf R N (b j))).hom
        (F.map (finiteSheafMatrixMap _ _ (fun j i => projectiveTwistMatrixEntrySheaf R m (p j i))) x) j) =
    ∑ i, projectiveTwistMatrixEntryTop R m (p j i)
      ((projectiveNegativeCechIntTopIso R m (a i)).hom (z i))
  rw [finiteSheafBiproductFunctorIso_matrix_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun g => g (z i)) (projectiveNegativeCechIntTopIso_matrixEntry R m (p j i))

local notation "Neg" => projectiveTwistSheafBiproduct R m
local notation "Pos" => projectivePositiveTwistBiproduct R m

set_option maxHeartbeats 1600000 in
/-- The actual complementary Čech cohomology groups pair perfectly. -/
def projectiveTwistCechFamilyPair (a e : I → ℕ) (ha : ∀ i, a i = K + e i) :
    (H 0).obj (Pos e) ≃ₗ[R] Module.Dual R ((H ((N : ℕ) : ℤ)).obj (Neg a)) :=
  (projectivePositiveCechIntBiproductZeroIso R m e).toLinearEquiv.trans
    ((projectiveTwistFamilyToTopDual R m a e ha).trans
      (projectiveNegativeCechIntBiproductTopEquiv R m a).dualMap)

/-- The top Čech cohomology of a sufficiently negative twist family is projective. -/
theorem projectiveTwistCechFamily_projective (a e : I → ℕ) (ha : ∀ i, a i = K + e i) :
    Projective ((H ((N : ℕ) : ℤ)).obj (Neg a)) := by
  let _ := (projectiveTwistTopFamily_finite_free R m a e ha).2
  let M := (H ((N : ℕ) : ℤ)).obj (Neg a)
  let _ : Module.Free R M := Module.Free.of_equiv (projectiveNegativeCechIntBiproductTopEquiv R m a).symm
  exact ModuleCat.projective_of_free (Module.Free.chooseBasis R M)

set_option maxHeartbeats 1500000 in
/-- An actual negative sheaf matrix and a map inducing its complementary global matrix
are adjoint with respect to the actual Čech family pairing. -/
theorem projectiveTwistCechFamilyPair_matrix
    {a e : I → ℕ} {b f : J → ℕ}
    (ha : ∀ i, a i = K + e i) (hb : ∀ j, b j = K + f j)
    (p : ∀ j i, ProjectiveTwistMatrixEntry R m (a i) (b j)) (g : Pos f ⟶ Pos e)
    (hg : ∀ x : (H 0).obj (Pos f),
      (projectivePositiveCechIntBiproductZeroIso R m e).hom ((H 0).map g x) =
        projectiveTwistMatrixGlobal R m ha hb p ((projectivePositiveCechIntBiproductZeroIso R m f).hom x))
    (x : (H 0).obj (Pos f)) :
    projectiveTwistCechFamilyPair R m a e ha ((H 0).map g x) =
      ((H ((N : ℕ) : ℤ)).map (projectiveTwistSheafMatrixMap R m a b p)).hom.dualMap
        (projectiveTwistCechFamilyPair R m b f hb x) := by
  apply LinearMap.ext
  intro y
  change projectiveTwistFamilyToTopDual R m a e ha
      ((projectivePositiveCechIntBiproductZeroIso R m e).hom ((H 0).map g x))
      (projectiveNegativeCechIntBiproductTopEquiv R m a y) =
    projectiveTwistFamilyToTopDual R m b f hb ((projectivePositiveCechIntBiproductZeroIso R m f).hom x)
      (projectiveNegativeCechIntBiproductTopEquiv R m b
        ((H ((N : ℕ) : ℤ)).map (projectiveTwistSheafMatrixMap R m a b p) y))
  exact (congrArg (fun s ↦ projectiveTwistFamilyToTopDual R m a e ha s
      (projectiveNegativeCechIntBiproductTopEquiv R m a y)) (hg x)).trans
    ((LinearMap.congr_fun (projectiveTwistFamilyToTopDual_matrix_natural R m ha hb p _) _).trans
      (congrArg (projectiveTwistFamilyToTopDual R m b f hb _)
        (projectiveNegativeCechIntBiproductTopEquiv_matrix R m a b p y).symm))

/-- Complementary transpose matrices induce adjoint maps on the actual Čech groups. -/
theorem projectiveTwistCechFamilyPair_positiveMatrix
    {a e : I → ℕ} {b f : J → ℕ}
    (ha : ∀ i, a i = K + e i) (hb : ∀ j, b j = K + f j)
    (p : ∀ j i, ProjectiveTwistMatrixEntry R m (a i) (b j))
    (x : (H 0).obj (Pos f)) :
    projectiveTwistCechFamilyPair R m a e ha
        ((H 0).map (projectivePositiveTwistSheafMatrixMap R m a e b f ha hb p) x) =
      ((H ((N : ℕ) : ℤ)).map (projectiveTwistSheafMatrixMap R m a b p)).hom.dualMap
        (projectiveTwistCechFamilyPair R m b f hb x) :=
  projectiveTwistCechFamilyPair_matrix R m ha hb p _
    (projectivePositiveCechIntBiproductZeroIso_matrix R m a e b f ha hb p) x

end QtSelection.Geometry.Canonical.ProjectiveSpace
