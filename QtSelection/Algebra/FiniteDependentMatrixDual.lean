module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Pi

/-!
# Duals of finite products and dependent matrices

The dual of a finite product is the product of the component duals. A
matrix of linear maps between two products acts on duals by transposing
the matrix and dualizing the entries.
-/

@[expose] public section

noncomputable section

namespace QtSelection

variable (R : Type*) [CommSemiring R]
  {I J : Type*} [Fintype I]
  (V : I → Type*) [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
  (W : J → Type*) [∀ j, AddCommMonoid (W j)] [∀ j, Module R (W j)]

/-- Sum of evaluations identifies the component duals with the dual of the product. -/
def finitePiDualEquiv : (∀ i, Module.Dual R (V i)) ≃ₗ[R] Module.Dual R (∀ i, V i) := by
  classical
  exact LinearMap.lsum R V R

theorem finitePiDualEquiv_apply (φ : ∀ i, Module.Dual R (V i)) (v : ∀ i, V i) :
    finitePiDualEquiv R V φ v = ∑ i, φ i (v i) := by
  classical
  simp [finitePiDualEquiv, LinearMap.sum_apply]

/-- The map between finite products whose entries are the given component maps. -/
def finiteDependentMatrixMap (A : ∀ j i, V i →ₗ[R] W j) :
    (∀ i, V i) →ₗ[R] (∀ j, W j) :=
  LinearMap.pi fun j => ∑ i, (A j i).comp (LinearMap.proj i)

theorem finiteDependentMatrixMap_apply (A : ∀ j i, V i →ₗ[R] W j) (v : ∀ i, V i) (j : J) :
    finiteDependentMatrixMap R V W A v j = ∑ i, A j i (v i) := by
  simp [finiteDependentMatrixMap, LinearMap.sum_apply]

/-- If component equivalences with duals make each matrix entry `A j i` adjoint to
`B i j`, then the matrices are adjoint under the dual of the finite product. -/
theorem finitePiDualEquiv_matrixMap_adjoint [Fintype J]
    {T : I → Type*} [∀ i, AddCommMonoid (T i)] [∀ i, Module R (T i)]
    {U : J → Type*} [∀ j, AddCommMonoid (U j)] [∀ j, Module R (U j)]
    (D : ∀ i, T i ≃ₗ[R] Module.Dual R (V i)) (E : ∀ j, U j ≃ₗ[R] Module.Dual R (W j))
    (A : ∀ j i, T i →ₗ[R] U j) (B : ∀ i j, W j →ₗ[R] V i)
    (h : ∀ i j t, E j (A j i t) = (D i t).comp (B i j)) (x : ∀ i, T i) :
    ((LinearEquiv.piCongrRight E).trans (finitePiDualEquiv R W))
        (finiteDependentMatrixMap R T U A x) =
      (((LinearEquiv.piCongrRight D).trans (finitePiDualEquiv R V)) x).comp
        (finiteDependentMatrixMap R W V B) := by
  apply LinearMap.ext
  intro v
  simp only [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, finitePiDualEquiv_apply,
    finiteDependentMatrixMap_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, h]
  exact Finset.sum_comm

end QtSelection
