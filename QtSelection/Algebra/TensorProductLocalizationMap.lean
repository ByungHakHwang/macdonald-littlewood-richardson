module

public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localizing both factors of a tensor product
-/

public section

noncomputable section

open scoped TensorProduct

namespace QtSelection.Algebra

variable {R S M N P Q : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]
  [AddCommGroup Q] [Module R Q] [Module S Q] [IsScalarTower R S Q]

variable (f : M →ₗ[R] P) (g : N →ₗ[R] Q)

/-- The tensor of two coefficient-extension maps takes values in the tensor
product formed over the extended ring. -/
@[expose] def tensorProductBaseChangeMap : M ⊗[R] N →ₗ[R] P ⊗[S] Q :=
  (TensorProduct.mapOfCompatibleSMul S R R P Q).comp (TensorProduct.map f g)

@[simp]
theorem tensorProductBaseChangeMap_tmul (m : M) (n : N) :
    tensorProductBaseChangeMap (S := S) f g (m ⊗ₜ[R] n) = f m ⊗ₜ[S] g n := rfl

/-- Base change of both factors gives base change of their tensor product. -/
theorem isBaseChange_tensorProductBaseChangeMap (hf : IsBaseChange S f) (hg : IsBaseChange S g) :
    IsBaseChange S (tensorProductBaseChangeMap (S := S) f g) := by
  let e := (TensorProduct.AlgebraTensorModule.distribBaseChange R S M N).trans
    (TensorProduct.congr hf.equiv hg.equiv)
  let u := (e.restrictScalars R).toLinearMap.comp (TensorProduct.mk R S (M ⊗[R] N) 1)
  have he : u = tensorProductBaseChangeMap (S := S) f g := by
    apply TensorProduct.ext'
    intro m n
    change TensorProduct.congr hf.equiv hg.equiv
      (TensorProduct.AlgebraTensorModule.distribBaseChange R S M N
        ((1 : S) ⊗ₜ[R] (m ⊗ₜ[R] n))) = _
    rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul,
      IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, one_smul, one_smul,
      tensorProductBaseChangeMap_tmul]
  exact IsBaseChange.of_equiv e (LinearMap.congr_fun he)

/-- Localizing both tensor factors localizes the original tensor product. -/
theorem isLocalizedModule_tensorProductBaseChangeMap (T : Submonoid R) [IsLocalization T S]
    [IsLocalizedModule T f] [IsLocalizedModule T g] :
    IsLocalizedModule T (tensorProductBaseChangeMap (S := S) f g) :=
  (isLocalizedModule_iff_isBaseChange T S _).mpr
    (isBaseChange_tensorProductBaseChangeMap (S := S) f g (IsLocalizedModule.isBaseChange T S f)
      (IsLocalizedModule.isBaseChange T S g))

end QtSelection.Algebra
