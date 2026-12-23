import QtSelection.Geometry.Character.SchurHomTor
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Reduction of Hom from a finite free representation

Reduction of the Hom space is identified with linear Hom over the residue
ring, including the action induced on its source and target.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "P" => IsLocalRing.maximalIdeal R
local notation "κ" => R ⧸ P
set_option hygiene true

variable {R C S M : Type u} [CommRing R] [CommRing C] [Algebra R C]
  [AddCommGroup S] [Module R S] [AddCommGroup M] [Module R M]

/-- The linear equivalence in the extension and restriction of scalars adjunction. -/
def extendScalarLinearHomEquiv (T : Type u) [AddCommGroup T] [Module R T] [Module C T]
    [IsScalarTower R C T] :
    (S →ₗ[R] T) ≃ₗ[R] ((C ⊗[R] S) →ₗ[C] T) :=
  (LinearMap.liftBaseChangeEquiv C).restrictScalars R

variable (C)
variable [Module.Free R S] [Module.Finite R S]

/-- Base change of finite free linear Hom is the Hom of the base changes. -/
def tensorLinearHomEquiv : (C ⊗[R] (S →ₗ[R] M)) ≃ₗ[R]
    ((C ⊗[R] S) →ₗ[C] (C ⊗[R] M)) :=
  (moduleFunctorLinearHomEquiv (S := S) (M := ModuleCat.of R M)
    ((tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R C))).trans
    (extendScalarLinearHomEquiv (S := S) (C := C) (C ⊗[R] M))

@[simp]
theorem tensorLinearHomEquiv_tmul_tmul (c d : C) (f : S →ₗ[R] M) (s : S) :
    tensorLinearHomEquiv C (c ⊗ₜ[R] f) (d ⊗ₜ[R] s) = d • (c ⊗ₜ[R] f s) := rfl

variable {C}
variable {G : Type u} [Group G]

/-- The representation obtained by extending the scalar ring. -/
def tensorRepresentation (V : Type u) [AddCommGroup V] [Module R V] (C : Type u)
    [CommRing C] [Algebra R C] (ρ : Representation R G V) : Representation C G (C ⊗[R] V) :=
  (Module.End.baseChangeHom R C V).toMonoidHom.comp ρ

@[simp]
theorem tensorRepresentation_tmul {V : Type u} [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (g : G) (c : C) (v : V) :
    tensorRepresentation V C ρ g (c ⊗ₜ[R] v) = c ⊗ₜ[R] ρ g v := rfl

variable [IsLocalRing R]

/-- The reduction of the relative Hom, expressed as Hom of the reduced modules. -/
def residueLinearHomEquiv : ((S →ₗ[R] M) ⧸ (P • (⊤ : Submodule R (S →ₗ[R] M)))) ≃ₗ[R]
    ((κ ⊗[R] S) →ₗ[κ] (κ ⊗[R] M)) :=
  (TensorProduct.quotTensorEquivQuotSMul (S →ₗ[R] M) P).symm.trans (tensorLinearHomEquiv κ)

@[simp]
theorem residueLinearHomEquiv_mk_tmul (f : S →ₗ[R] M) (c : κ) (s : S) :
    residueLinearHomEquiv (Submodule.Quotient.mk f) (c ⊗ₜ[R] s) = c ⊗ₜ[R] f s := by
  change tensorLinearHomEquiv κ
    ((TensorProduct.quotTensorEquivQuotSMul (S →ₗ[R] M) P).symm (Submodule.Quotient.mk f))
      (c ⊗ₜ[R] s) = _
  rw [TensorProduct.quotTensorEquivQuotSMul_symm_mk, tensorLinearHomEquiv_tmul_tmul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable [Fintype G] [Invertible (Fintype.card G : R)]

end QtSelection.Geometry.Character
