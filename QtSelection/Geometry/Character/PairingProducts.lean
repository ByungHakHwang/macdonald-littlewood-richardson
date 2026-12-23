import QtSelection.Geometry.Column.SplittingPairingTower
import Mathlib.LinearAlgebra.Contraction

/-!
# Tensor products and finite products of perfect pairings

A tensor product of perfect multiplication pairings on finite projective
algebras is perfect. For a finite product of algebras, perfectness on each
component implies perfectness on the product.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Column

section TensorProduct

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- The product of two functionals on the tensor product algebra. -/
def tensorProductFunctional (τ : A →ₗ[R] R) (η : B →ₗ[R] R) : A ⊗[R] B →ₗ[R] R :=
  TensorProduct.dualDistrib R A B (τ ⊗ₜ[R] η)

@[simp]
theorem tensorProductFunctional_tmul (τ : A →ₗ[R] R) (η : B →ₗ[R] R) (a : A) (b : B) :
    tensorProductFunctional τ η (a ⊗ₜ[R] b) = τ a * η b :=
  TensorProduct.dualDistrib_apply τ η a b

/-- The tensor product functional on two finite projective algebras with
perfect multiplication pairings also has a perfect multiplication pairing. -/
theorem splittingProductPairing_bijective_tensorProduct [Module.Finite R A] [Module.Finite R B]
    [Module.Projective R A] [Module.Projective R B]
    (τ : A →ₗ[R] R) (η : B →ₗ[R] R)
    (hτ : Function.Bijective (splittingProductPairing τ))
    (hη : Function.Bijective (splittingProductPairing η)) :
    Function.Bijective (splittingProductPairing (tensorProductFunctional τ η)) := by
  let eA := LinearEquiv.ofBijective (splittingProductPairing τ) hτ
  let eB := LinearEquiv.ofBijective (splittingProductPairing η) hη
  let e := (TensorProduct.congr eA eB).trans (TensorProduct.dualDistribEquiv R A B)
  have h : e.toLinearMap = splittingProductPairing (tensorProductFunctional τ η) := by
    apply TensorProduct.ext'
    intro a b
    apply TensorProduct.ext'
    intro a' b'
    change TensorProduct.dualDistribEquiv R A B
        (TensorProduct.congr eA eB (a ⊗ₜ[R] b)) (a' ⊗ₜ[R] b') =
      splittingProductPairing (tensorProductFunctional τ η) (a ⊗ₜ[R] b) (a' ⊗ₜ[R] b')
    rw [TensorProduct.congr_tmul, TensorProduct.dualDistribEquiv_tmul_tmul,
      splittingProductPairing_apply, Algebra.TensorProduct.tmul_mul_tmul,
      tensorProductFunctional_tmul]
    exact mul_comm _ _
  rw [← h]
  exact e.bijective

end TensorProduct

section Product

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq ι]
  {B : ι → Type*} [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]

/-- A functional restricted to the elements supported on one factor. -/
def productComponentFunctional (e : A ≃ₐ[R] (∀ i, B i)) (τ : A →ₗ[R] R) (i : ι) : B i →ₗ[R] R :=
  τ.comp (e.symm.toLinearEquiv.toLinearMap.comp (LinearMap.single R B i))

@[simp]
theorem productComponentFunctional_apply (e : A ≃ₐ[R] (∀ i, B i)) (τ : A →ₗ[R] R)
    (i : ι) (x : B i) : productComponentFunctional e τ i x = τ (e.symm (Pi.single i x)) := rfl

/-- Perfect multiplication pairings on the factors of a finite product give
a perfect multiplication pairing on the product algebra. -/
theorem splittingProductPairing_bijective_of_components [Finite ι]
    (e : A ≃ₐ[R] (∀ i, B i)) (τ : A →ₗ[R] R)
    (h : ∀ i, Function.Bijective (splittingProductPairing (productComponentFunctional e τ i))) :
    Function.Bijective (splittingProductPairing τ) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hMul (a : A) (i : ι) (b : B i) :
      a * e.symm (Pi.single i b) = e.symm (Pi.single i (e a i * b)) := by
    apply e.injective
    rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, Pi.single_mul_right]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    apply e.injective
    rw [map_zero]
    funext i
    change e a i = 0
    apply (injective_iff_map_eq_zero _).mp (h i).1
    apply LinearMap.ext
    intro b
    have hab := LinearMap.congr_fun ha (e.symm (Pi.single i b))
    rw [splittingProductPairing_apply, hMul] at hab
    exact hab
  · intro φ
    choose c hc using fun i ↦ (h i).2 (productComponentFunctional e φ i)
    refine ⟨e.symm c, ?_⟩
    apply LinearMap.ext
    intro a
    have hSum : ∑ i, e.symm (Pi.single i (e a i)) = a := by
      rw [← map_sum, LinearMap.sum_single_apply, e.symm_apply_apply]
    calc
      splittingProductPairing τ (e.symm c) a =
          ∑ i, splittingProductPairing τ (e.symm c) (e.symm (Pi.single i (e a i))) := by
        rw [← map_sum, hSum]
      _ = ∑ i, φ (e.symm (Pi.single i (e a i))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [splittingProductPairing_apply, hMul, e.apply_symm_apply]
        exact LinearMap.congr_fun (hc i) (e a i)
      _ = φ a := by rw [← map_sum, hSum]

end Product

end QtSelection.Geometry.Character
