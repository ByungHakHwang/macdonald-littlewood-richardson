import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Additive maps that commute on pure tensors

An additive map intertwines two additive endomorphisms if it does so on
pure tensors.
-/

open scoped TensorProduct

namespace QtSelection.Algebra

variable {R M N P Q V F G H : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [AddCommMonoid Q] [Module R M] [Module R N] [Module R P] [Module R Q] [AddCommMonoid V]

/-- An additive map intertwines two additive endomorphisms if it does so on pure tensors. -/
theorem semiconj_of_tmul [FunLike F (M ⊗[R] N) V] [AddMonoidHomClass F (M ⊗[R] N) V]
    [FunLike G (M ⊗[R] N) (M ⊗[R] N)] [AddMonoidHomClass G (M ⊗[R] N) (M ⊗[R] N)]
    [FunLike H V V] [AddMonoidHomClass H V V] (f : F) (φ : G) (ψ : H)
    (h : ∀ x y, f (φ (x ⊗ₜ y)) = ψ (f (x ⊗ₜ y))) : Function.Semiconj f φ ψ := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact h x y
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Module R M] [Module R N] in
/-- The same criterion for one fixed left factor and the pure tensors of the right factor. -/
theorem tmul_semiconj_of_tmul_tmul {S : Type*} [CommSemiring S] [Module S M] [Module S N] [Module R (M ⊗[S] N)]
    [FunLike F (Q ⊗[R] (M ⊗[S] N)) V] [AddMonoidHomClass F (Q ⊗[R] (M ⊗[S] N)) V]
    [FunLike G (M ⊗[S] N) (M ⊗[S] N)] [AddMonoidHomClass G (M ⊗[S] N) (M ⊗[S] N)]
    [FunLike H V V] [AddMonoidHomClass H V V] (f : F) (φ : G) (ψ : H) (q : Q)
    (h : ∀ x y, f (q ⊗ₜ φ (x ⊗ₜ y)) = ψ (f (q ⊗ₜ (x ⊗ₜ y)))) (t : M ⊗[S] N) :
    f (q ⊗ₜ φ t) = ψ (f (q ⊗ₜ t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact h x y
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]

/-- The same criterion for the pure tensors of a triple product on the right. -/
theorem tmul_semiconj_of_tmul [FunLike F (Q ⊗[R] ((M ⊗[R] N) ⊗[R] P)) V]
    [AddMonoidHomClass F (Q ⊗[R] ((M ⊗[R] N) ⊗[R] P)) V]
    [FunLike G ((M ⊗[R] N) ⊗[R] P) ((M ⊗[R] N) ⊗[R] P)]
    [AddMonoidHomClass G ((M ⊗[R] N) ⊗[R] P) ((M ⊗[R] N) ⊗[R] P)]
    [FunLike H V V] [AddMonoidHomClass H V V] (f : F) (φ : G) (ψ : H) (q : Q)
    (h : ∀ x y z, f (q ⊗ₜ φ ((x ⊗ₜ y) ⊗ₜ z)) = ψ (f (q ⊗ₜ ((x ⊗ₜ y) ⊗ₜ z)))) (t : (M ⊗[R] N) ⊗[R] P) :
    f (q ⊗ₜ φ t) = ψ (f (q ⊗ₜ t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul v z =>
    induction v using TensorProduct.inductionOn with
    | tmul x y => exact h x y z
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, hx, hy]
  | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]

end QtSelection.Algebra
