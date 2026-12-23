import QtSelection.Geometry.SignIdeal
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tensoring perfect framed multiplication pairings
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.SignIdeal

variable {R A B ι κ : Type*} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B] [Fintype ι] [Fintype κ]

/-- The tensor product of the two framed projections. -/
def tensorProjection (p : A →ₗ[R] R) (q : B →ₗ[R] R) : A ⊗[R] B →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map p q)

@[simp]
theorem tensorProjection_tmul (p : A →ₗ[R] R) (q : B →ₗ[R] R) (a : A) (b : B) :
    tensorProjection p q (a ⊗ₜ[R] b) = p a * q b := by
  simp [tensorProjection, smul_eq_mul]

end QtSelection.Geometry.SignIdeal
