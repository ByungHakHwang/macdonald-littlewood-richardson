import QtSelection.Geometry.Canonical.AffineDeterminantOpenRestriction

/-!
# Native affine determinant functionals after coefficient extension
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option backward.isDefEq.respectTransparency false

/-- Scalar extension of a functional as a map over the ordinary base. -/
def affineDeterminantTensorFunctional (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (H : ModuleCat.{u} R) (v : H →ₗ[R] R) :
    ((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A (A ⊗[R] H))) ⟶
    ((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A)) :=
  (ModuleCat.restrictScalars (algebraMap R A)).map
    (ModuleCat.ofHom (LinearMap.liftBaseChange A ((Algebra.linearMap R A).comp v)))

section ScalarTower

variable (R A T B : Type u) [CommRing R] [CommRing A] [CommRing T] [CommRing B]
  [Algebra R A] [Algebra R T] [Algebra A B] [Algebra T B] [Algebra R B]
  [IsScalarTower R A B] [IsScalarTower R T B]
  (H : ModuleCat.{u} R) (H' : ModuleCat.{u} T) (d : T ⊗[R] H ≃ₗ[T] H')
  (v : H →ₗ[R] R) (v' : H' →ₗ[T] T)

/-- When a functional has its coefficient extension on the original
generators, evaluation on every native determinant tensor commutes with
restriction to the common coefficient chart. -/
theorem affineDeterminantTensorCoefficientEquiv_functional
    (hd : ∀ x : H, v' (d ((1 : T) ⊗ₜ[R] x)) = algebraMap R T (v x))
    (z : A ⊗[R] H) :
    affineDeterminantTensorFunctional T B H' v'
      (affineDeterminantTensorCoefficientEquiv R A T B H H' d ((1 : B) ⊗ₜ[A] z)) =
    algebraMap A B (affineDeterminantTensorFunctional R A H v z) := by
  let e := affineDeterminantTensorCoefficientEquiv R A T B H H' d
  let s := affineDeterminantTensorFunctional R A H v
  let s' := affineDeterminantTensorFunctional T B H' v'
  change s' (e ((1 : B) ⊗ₜ[A] z)) = algebraMap A B (s z)
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    change s' (affineDeterminantTensorCoefficientEquiv R A T B H H' d
      ((1 : B) ⊗ₜ[A] (a ⊗ₜ[R] x))) = algebraMap A B (s (a ⊗ₜ[R] x))
    rw [affineDeterminantTensorCoefficientEquiv_one_tmul]
    change LinearMap.liftBaseChange B ((Algebra.linearMap T B).comp v')
      (algebraMap A B a ⊗ₜ[T] d ((1 : T) ⊗ₜ[R] x)) =
        algebraMap A B (LinearMap.liftBaseChange A ((Algebra.linearMap R A).comp v) (a ⊗ₜ[R] x))
    simp only [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, Algebra.linearMap_apply,
      smul_eq_mul, hd, map_mul]
    rw [← IsScalarTower.algebraMap_apply R T B, ← IsScalarTower.algebraMap_apply R A B]
  | add x y hx hy =>
    rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, hx, hy]

end ScalarTower

end QtSelection.Geometry.Canonical
