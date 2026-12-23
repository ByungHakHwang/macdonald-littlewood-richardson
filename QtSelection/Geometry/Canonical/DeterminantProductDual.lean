import QtSelection.Geometry.Canonical.AffineDualBaseChange

/-!
# Product pairings with values in a line

A line-valued functional defines a canonical map from the dual of the
line after scalar extension to the relative dual of the algebra.
Perfectness can be checked in a frame of the line.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

open Column TensorProduct.AlgebraTensorModule

variable {R A W : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup W] [Module R W]

/-- Evaluate a line functional on the line-valued product pairing. -/
def determinantProductDual (θ : A →ₗ[R] W) :
    A ⊗[R] Module.Dual R W →ₗ[A] affineAlgebraDual R A :=
  ((AffineCoinduced.linearEquiv R A R).symm.toLinearMap ∘ₗ θ.dualMap).liftBaseChange A

@[simp]
theorem determinantProductDual_tmul_apply (θ : A →ₗ[R] W) (x y : A)
    (ℓ : Module.Dual R W) :
    (determinantProductDual θ (x ⊗ₜ[R] ℓ)).eval y = ℓ (θ (x * y)) := by
  rw [determinantProductDual, LinearMap.liftBaseChange_tmul, AffineCoinduced.eval_smul]
  exact LinearMap.congr_fun ((AffineCoinduced.linearEquiv R A R).apply_symm_apply _) _

/-- When the scalar product pairing in a frame is perfect, the canonical
line-valued product pairing identifies the pulled-back dual line with
the relative dual of the algebra. -/
def determinantProductDualEquiv (θ : A →ₗ[R] W) (frame : W ≃ₗ[R] R)
    (h : Function.Bijective (splittingProductPairing (frame.toLinearMap.comp θ))) :
    A ⊗[R] Module.Dual R W ≃ₗ[A] affineAlgebraDual R A := by
  let c : Module.Dual R W ≃ₗ[R] R :=
    (Module.Dual.congr frame).trans (LinearMap.ringLmapEquivSelf R R R)
  let e := (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A A) c).trans
    (TensorProduct.AlgebraTensorModule.rid R A A)
  let l := affineAlgebraDualEquivOfPerfectPairing R A (frame.toLinearMap.comp θ) h
  have he : determinantProductDual θ = (e.trans l).toLinearMap := by
    apply (TensorProduct.isBaseChange R (Module.Dual R W) A).algHom_ext
    intro ℓ
    apply AffineCoinduced.ext
    intro y
    change (determinantProductDual θ (1 ⊗ₜ[R] ℓ)).eval y = (l (e (1 ⊗ₜ[R] ℓ))).eval y
    rw [determinantProductDual_tmul_apply, one_mul]
    have heℓ : e (1 ⊗ₜ[R] ℓ) = c ℓ • (1 : A) := by
      simp only [e, LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
        LinearEquiv.refl_apply, TensorProduct.AlgebraTensorModule.rid_tmul]
    rw [heℓ]
    change ℓ (θ y) = frame (θ (y * (c ℓ • (1 : A))))
    rw [mul_comm y, smul_mul_assoc, one_mul, map_smul, map_smul]
    have hℓ : ℓ.comp frame.symm.toLinearMap = (LinearMap.ringLmapEquivSelf R R R).symm (c ℓ) := by
      apply (LinearMap.ringLmapEquivSelf R R R).injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    have hθ := LinearMap.congr_fun hℓ (frame (θ y))
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.ringLmapEquivSelf_symm_apply, LinearMap.smulRight_apply, Module.End.one_apply,
      smul_eq_mul, mul_comm] using hθ
  exact LinearEquiv.ofBijective (determinantProductDual θ) (he.symm ▸ (e.trans l).bijective)

end QtSelection.Geometry.Canonical
