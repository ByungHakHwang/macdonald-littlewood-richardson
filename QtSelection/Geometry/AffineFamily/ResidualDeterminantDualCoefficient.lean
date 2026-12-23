import QtSelection.Geometry.AffineFamily.ResidualDeterminantDual
import QtSelection.Geometry.Canonical.SmoothClosedImmersionAdjunctionNaturality

/-!
# Coefficient change of the determinant dual of adjacent families
-/

noncomputable section

open Module QtSelection.Algebra
open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

section Dual

variable {R T L M N L' M' N' : Type*} [CommRing R] [CommRing T] [Algebra R T]
  [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.Projective R L]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L'] [Module R L'] [Module T L'] [IsScalarTower R T L']
  [Module.Finite T L'] [Module.Projective T L']
  [AddCommGroup M'] [Module R M'] [Module T M'] [IsScalarTower R T M']
  [AddCommGroup N'] [Module R N'] [Module T N'] [IsScalarTower R T N']

variable {u : L →ₗ[R] L'} {v : M →ₗ[R] M'} {w : N →ₗ[R] N'}
  (hu : IsBaseChange T u) (hv : IsBaseChange T v) (hw : IsBaseChange T w)

private theorem tensorDualCoefficient_eval (z : Dual R L ⊗[R] Dual R M) (x : L) (y : M) :
    tensorProductDualEquiv (tensorCoefficientMap (A := T) hu.toDual hv.toDual z) (u x ⊗ₜ[T] v y) =
      algebraMap R T (tensorProductDualEquiv z (x ⊗ₜ[R] y)) := by
  induction z using TensorProduct.inductionOn with
  | tmul φ ψ =>
    rw [tensorCoefficientMap_tmul, tensorProductDualEquiv_tmul, tensorProductDualEquiv_tmul,
      IsBaseChange.toDual_comp_apply, IsBaseChange.toDual_comp_apply, map_mul]
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]

private def dualTensorEquiv (e : L ⊗[R] M ≃ₗ[R] N) :
    Dual R N ≃ₗ[R] Dual R L ⊗[R] Dual R M :=
  e.dualMap.trans tensorProductDualEquiv.symm

private theorem dualTensorEquiv_eval (e : L ⊗[R] M ≃ₗ[R] N) (φ : Dual R N) (x : L) (y : M) :
    tensorProductDualEquiv (dualTensorEquiv e φ) (x ⊗ₜ[R] y) = φ (e (x ⊗ₜ[R] y)) := by
  simp only [dualTensorEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- A coefficient comparison of determinant tensors gives the corresponding
coefficient comparison of the dual determinant tensors. -/
private theorem dualTensorEquiv_coefficient (e : L ⊗[R] M ≃ₗ[R] N) (e' : L' ⊗[T] M' ≃ₗ[T] N')
    (he : ∀ x y, e' (u x ⊗ₜ[T] v y) = w (e (x ⊗ₜ[R] y))) (φ : Dual R N) :
    dualTensorEquiv e' (hw.toDual φ) =
      tensorCoefficientMap (A := T) hu.toDual hv.toDual (dualTensorEquiv e φ) := by
  let f := tensorProductDualEquiv (dualTensorEquiv e' (hw.toDual φ))
  let g := tensorProductDualEquiv (tensorCoefficientMap (A := T) hu.toDual hv.toDual (dualTensorEquiv e φ))
  have hfg (x : L) (y : M) : f (u x ⊗ₜ[T] v y) = g (u x ⊗ₜ[T] v y) := by
    dsimp only [f, g]
    rw [dualTensorEquiv_eval, he, IsBaseChange.toDual_comp_apply,
      tensorDualCoefficient_eval, dualTensorEquiv_eval]
  apply tensorProductDualEquiv.injective
  change f = g
  apply TensorProduct.ext'
  intro x y
  let m := TensorProduct.mk T L' M'
  have hx : f.comp (m.flip y) = g.comp (m.flip y) := by
    apply hu.algHom_ext
    intro x₀
    have hy : f.comp (m (u x₀)) = g.comp (m (u x₀)) := hv.algHom_ext _ _ (hfg x₀)
    exact LinearMap.congr_fun hy y
  exact LinearMap.congr_fun hx x

end Dual

variable {σ R T : Type*} [CommRing R] [CommRing T] [Algebra R T] {n : ℕ}
  (F : AffineFamily σ R n) (G : AffineFamily σ R (n + 1)) (h : G.ideal ≤ F.ideal)

local notation "F'" => F.baseChange (algebraMap R T)
local notation "G'" => G.baseChange (algebraMap R T)
local notation "h'" => baseChange_ideal_le F G h (algebraMap R T)
local notation "DG" => ⋀[R]^(n + 1) (MvPolynomial σ R ⧸ G.ideal)
local notation "hu" => containmentKernelCoefficientMap_isBaseChange T F G h
local notation "hv" => exteriorCoefficientMap_isBaseChange (familyQuotientCoefficientMap_isBaseChange T F) n
local notation "hw" => exteriorCoefficientMap_isBaseChange (familyQuotientCoefficientMap_isBaseChange T G) (n + 1)

/-- The dual determinant identification of adjacent families is natural
under coefficient change, using the canonical extension maps of all three duals. -/
theorem containmentDeterminantDualEquiv_coefficient (φ : Dual R DG) :
    containmentDeterminantDualEquiv F' G' h' ((hw).toDual φ) =
      tensorCoefficientMap (A := T) (hu).toDual (hv).toDual (containmentDeterminantDualEquiv F G h φ) :=
  dualTensorEquiv_coefficient (hu) (hv) (hw) (containmentDeterminantEquiv F G h)
    (containmentDeterminantEquiv F' G' h') (containmentDeterminantEquiv_coefficient_tmul F G h) φ

end QtSelection.Geometry.AffineFamily
