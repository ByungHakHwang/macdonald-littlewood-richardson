import QtSelection.Geometry.Canonical.AffineDualBaseChange
import Mathlib.LinearAlgebra.Contraction

/-!
# Affine projection formula for the relative dual

After restricting scalars, tensoring the pulled-back base module with the
relative dual over the extension ring agrees with tensoring over the base.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

open TensorProduct.AlgebraTensorModule

variable (R A W : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup W] [Module R W]

/-- Tensoring with the relative dual commutes with affine scalar restriction
and scalar extension. -/
def affineDualProjectionFormula :
    W ⊗[R] (A →ₗ[R] R) ≃ₗ[R] (A ⊗[R] W) ⊗[A] affineAlgebraDual R A :=
  TensorProduct.comm R W (A →ₗ[R] R) ≪≫ₗ
    TensorProduct.congr (AffineCoinduced.linearEquiv R A R).symm (LinearEquiv.refl R W) ≪≫ₗ
    (cancelBaseChange R A A (affineAlgebraDual R A) W).symm.restrictScalars R ≪≫ₗ
    (TensorProduct.comm A (affineAlgebraDual R A) (A ⊗[R] W)).restrictScalars R

@[simp]
theorem affineDualProjectionFormula_tmul (w : W) (τ : A →ₗ[R] R) :
    affineDualProjectionFormula R A W (w ⊗ₜ[R] τ) =
      ((1 : A) ⊗ₜ[R] w) ⊗ₜ[A] (AffineCoinduced.linearEquiv R A R).symm τ :=
  rfl

@[simp]
theorem affineDualProjectionFormula_symm_tmul (a : A) (w : W) (τ : affineAlgebraDual R A) :
    (affineDualProjectionFormula R A W).symm ((a ⊗ₜ[R] w) ⊗ₜ[A] τ) =
      w ⊗ₜ[R] (a • τ).eval :=
  rfl

variable {W} {W' : Type*} [AddCommGroup W'] [Module R W']

variable (W)

/-- The affine projection formula map to scalar coinduction. -/
def affineDualProjectionToCoinduced :
    (A ⊗[R] W) ⊗[A] affineAlgebraDual R A →ₗ[A] AffineCoinduced R A W :=
  AffineCoinduced.coinduce (R := R) (A := A) (V := W)
    (M := (A ⊗[R] W) ⊗[A] affineAlgebraDual R A) <|
    (LinearMap.applyₗ (R := R) (1 : A)) ∘ₗ dualTensorHom R A W ∘ₗ
      (TensorProduct.comm R W (A →ₗ[R] R)).toLinearMap ∘ₗ
        (affineDualProjectionFormula R A W).symm.toLinearMap

@[simp]
theorem affineDualProjectionToCoinduced_tmul_eval (a : A) (w : W)
    (τ : affineAlgebraDual R A) (b : A) :
    (affineDualProjectionToCoinduced R A W ((a ⊗ₜ[R] w) ⊗ₜ[A] τ)).eval b =
      τ.eval (a * b) • w := by
  simp only [affineDualProjectionToCoinduced, AffineCoinduced.coinduce_eval,
    LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.smul_tmul',
    smul_eq_mul, affineDualProjectionFormula_symm_tmul, TensorProduct.comm_tmul,
    LinearMap.applyₗ_apply_apply, dualTensorHom_apply, AffineCoinduced.eval_smul, mul_one,
    mul_comm b a]

/-- For a finite projective algebra, tensoring a pulled-back base module with
the relative dual realizes its coinduction. -/
def affineDualProjectionCoinducedEquiv [Module.Finite R A] [Module.Projective R A] :
    (A ⊗[R] W) ⊗[A] affineAlgebraDual R A ≃ₗ[A] AffineCoinduced R A W := by
  let e : (A ⊗[R] W) ⊗[A] affineAlgebraDual R A ≃ₗ[R] AffineCoinduced R A W :=
    (affineDualProjectionFormula R A W).symm ≪≫ₗ
      TensorProduct.comm R W (A →ₗ[R] R) ≪≫ₗ
      dualTensorHomEquiv R A W ≪≫ₗ (AffineCoinduced.linearEquiv R A W).symm
  refine LinearEquiv.ofBijective (affineDualProjectionToCoinduced R A W) ?_
  have hAgree (t : (A ⊗[R] W) ⊗[A] affineAlgebraDual R A) :
      affineDualProjectionToCoinduced R A W t = e t := by
    induction t using TensorProduct.inductionOn with
    | tmul v τ =>
      induction v using TensorProduct.inductionOn with
      | tmul a w =>
        apply AffineCoinduced.ext
        intro b
        simp only [affineDualProjectionToCoinduced_tmul_eval, e, LinearEquiv.trans_apply,
          affineDualProjectionFormula_symm_tmul, TensorProduct.comm_tmul, AffineCoinduced.eval,
          LinearEquiv.apply_symm_apply, dualTensorHomEquiv_tmul, AffineCoinduced.eval_smul]
      | add v₁ v₂ h₁ h₂ =>
        rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂]
  exact (funext hAgree).symm ▸ e.bijective

@[simp]
theorem affineDualProjectionCoinducedEquiv_tmul_eval [Module.Finite R A] [Module.Projective R A]
    (a : A) (w : W) (τ : affineAlgebraDual R A) (b : A) :
    (affineDualProjectionCoinducedEquiv R A W ((a ⊗ₜ[R] w) ⊗ₜ[A] τ)).eval b =
      τ.eval (a * b) • w :=
  affineDualProjectionToCoinduced_tmul_eval R A W a w τ b

variable (C : Type*) [CommRing C] [Algebra R C]

end QtSelection.Geometry.Canonical
