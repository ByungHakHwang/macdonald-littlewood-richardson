import Mathlib.LinearAlgebra.Dual.BaseChange
import QtSelection.Algebra.ExteriorDualProjective
import QtSelection.Algebra.ExteriorPowerBaseChange
import QtSelection.Algebra.SplitComplexDeterminant

/-!
# Base change of the dual of a finite projective module
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Algebra

open Module

variable (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

private theorem tensorOne_isBaseChange : IsBaseChange A (TensorProduct.mk R A M 1) :=
  IsBaseChange.of_equiv (LinearEquiv.refl A (A ⊗[R] M)) (fun _ ↦ rfl)

/-- The canonical map from the scalar extension of the dual to the dual of
the scalar extension. -/
def moduleDualBaseChangeLinear : A ⊗[R] Dual R M →ₗ[A] Dual A (A ⊗[R] M) :=
  ((tensorOne_isBaseChange R A M).toDual).liftBaseChange A

@[simp]
theorem moduleDualBaseChangeLinear_tmul_tmul (a b : A) (f : Dual R M) (x : M) :
    moduleDualBaseChangeLinear R A M (a ⊗ₜ[R] f) (b ⊗ₜ[R] x) =
      (a * b) * algebraMap R A (f x) := by
  rw [moduleDualBaseChangeLinear, LinearMap.liftBaseChange_tmul]
  have hb : b ⊗ₜ[R] x = b • ((1 : A) ⊗ₜ[R] x) := by simp [TensorProduct.smul_tmul']
  rw [hb, LinearMap.smul_apply, map_smul]
  change a • (b • (tensorOne_isBaseChange R A M).toDual f ((TensorProduct.mk R A M 1) x)) = _
  rw [IsBaseChange.toDual_comp_apply, ← mul_smul, smul_eq_mul]

variable {M} {N : Type*} [AddCommGroup N] [Module R N]

variable (M)

/-- The canonical scalar extension map on the dual is bijective for finite
projective modules. -/
theorem moduleDualBaseChangeLinear_bijective [Module.Finite R M] [Module.Projective R M] :
    Function.Bijective (moduleDualBaseChangeLinear R A M) := by
  let e := (TensorProduct.comm R A (Dual R M)).trans
    ((dualTensorHomEquiv R M A).trans
      ((LinearMap.liftBaseChangeEquiv A : (M →ₗ[R] A) ≃ₗ[A] Dual A (A ⊗[R] M)).restrictScalars R))
  have h : ⇑(moduleDualBaseChangeLinear R A M) = ⇑e := by
    funext z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a f =>
      apply TensorProduct.AlgebraTensorModule.ext
      intro b x
      change moduleDualBaseChangeLinear R A M (a ⊗ₜ[R] f) (b ⊗ₜ[R] x) =
        (dualTensorHomEquiv R M A (f ⊗ₜ[R] a)).liftBaseChange A (b ⊗ₜ[R] x)
      rw [moduleDualBaseChangeLinear_tmul_tmul, LinearMap.liftBaseChange_tmul,
        dualTensorHomEquiv_tmul]
      change _ = b * (f x • a)
      rw [Algebra.smul_def]
      ac_rfl
  exact h.symm ▸ e.bijective

/-- Duality commutes with arbitrary coefficient extension for finite projective modules. -/
def moduleDualBaseChangeProjective [Module.Finite R M] [Module.Projective R M] :
    A ⊗[R] Dual R M ≃ₗ[A] Dual A (A ⊗[R] M) :=
  LinearEquiv.ofBijective (moduleDualBaseChangeLinear R A M)
    (moduleDualBaseChangeLinear_bijective R A M)

@[simp]
theorem moduleDualBaseChangeProjective_tmul_tmul [Module.Finite R M] [Module.Projective R M]
    (a b : A) (f : Dual R M) (x : M) :
    moduleDualBaseChangeProjective R A M (a ⊗ₜ[R] f) (b ⊗ₜ[R] x) =
      (a * b) * algebraMap R A (f x) :=
  moduleDualBaseChangeLinear_tmul_tmul R A M a b f x

variable [Module.Finite R M] [Module.Projective R M]

/-- The exterior power of the dual commutes with extending coefficients. -/
def exteriorDualBaseChangeProjective (n : ℕ) :
    (A ⊗[R] (⋀[R]^n (Dual R M))) ≃ₗ[A] ⋀[A]^n (Dual A (A ⊗[R] M)) :=
  (exteriorPowerBaseChange R A (Dual R M) n).trans
    (exteriorMapEquiv n (moduleDualBaseChangeProjective R A M))

@[simp]
theorem exteriorDualBaseChangeProjective_tmul_ιMulti (n : ℕ) (a : A) (f : Fin n → Dual R M) :
    exteriorDualBaseChangeProjective R A M n (a ⊗ₜ[R] exteriorPower.ιMulti R n f) =
      a • exteriorPower.ιMulti A n
        (fun i ↦ moduleDualBaseChangeProjective R A M ((1 : A) ⊗ₜ[R] f i)) := by
  change exteriorPower.map n (moduleDualBaseChangeProjective R A M).toLinearMap
    (exteriorPowerBaseChange R A (Dual R M) n (a ⊗ₜ[R] exteriorPower.ιMulti R n f)) = _
  rw [exteriorPowerBaseChange_tmul_ιMulti, map_smul, exteriorPower.map_apply_ιMulti]
  rfl

end QtSelection.Algebra
