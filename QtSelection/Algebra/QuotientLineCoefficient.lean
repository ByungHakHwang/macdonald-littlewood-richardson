import QtSelection.Algebra.ExteriorPairingCoefficient
import QtSelection.Algebra.QuotientLineNaturality

/-!
# Coefficient maps of a line recovered by determinant cancellation
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Algebra

set_option quotPrecheck false
set_option hygiene false
local notation "extMap" => exteriorCoefficientMap (A := A)
local notation "tensorMap" => tensorCoefficientMap (A := A)
set_option hygiene true

variable {R A M M' K K' W W' : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup K] [Module R K] [AddCommGroup W] [Module R W]
  [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
  [AddCommGroup K'] [Module R K'] [Module A K'] [IsScalarTower R A K']
  [AddCommGroup W'] [Module R W'] [Module A W'] [IsScalarTower R A W']

private theorem exteriorOneEquiv_coefficient (u : K →ₗ[R] K') (x : ⋀[R]^1 K) :
    exteriorPower.oneEquiv A K' (extMap 1 u x) = u (exteriorPower.oneEquiv R K x) := by
  have h : ((exteriorPower.oneEquiv A K').toLinearMap.restrictScalars R).comp (extMap 1 u) =
      u.comp (exteriorPower.oneEquiv R K).toLinearMap := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro a
    change exteriorPower.oneEquiv A K' (extMap 1 u (exteriorPower.ιMulti R 1 a)) =
      u (exteriorPower.oneEquiv R K (exteriorPower.ιMulti R 1 a))
    rw [exteriorCoefficientMap_ιMulti, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti]
    rfl
  exact LinearMap.congr_fun h x

/-- The quotient-line cancellation commutes with a coefficient map
intertwining the residual splitting. -/
theorem splitQuotientLineEquiv_coefficient {n : ℕ}
    (bK : Basis (Fin 1) R K) (bK' : Basis (Fin 1) A K')
    (bW : Basis (Fin n) R W) (bW' : Basis (Fin n) A W')
    (e : M ≃ₗ[R] K × W) (e' : M' ≃ₗ[A] K' × W')
    (uK : K →ₗ[R] K') (uM : M →ₗ[R] M') (uW : W →ₗ[R] W') (hW : IsBaseChange A uW)
    (he : ∀ x : K × W, uM (e.symm x) = e'.symm (uK x.1, uW x.2))
    (z : (⋀[R]^(1 + n) M) ⊗[R] (⋀[R]^n (Dual R W))) :
    splitQuotientLineEquiv bK' bW' e'
        (tensorMap (extMap (1 + n) uM) (extMap n hW.toDual) z) =
      uK (splitQuotientLineEquiv bK bW e z) := by
  induction z using TensorProduct.inductionOn with
  | tmul m d =>
    rw [tensorCoefficientMap_tmul]
    obtain ⟨t, rfl⟩ := (splitDeterminantLineEquiv bK bW e).surjective m
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      rw [← splitDeterminantLineEquiv_coefficient bK bK' bW bW' e e' uK uM uW he,
        tensorCoefficientMap_tmul, splitQuotientLineEquiv_on_wedges, splitQuotientLineEquiv_on_wedges,
        exteriorOneEquiv_coefficient, map_smul]
      change exteriorPower.pairingDual A W' n (extMap n hW.toDual d) (extMap n uW y) •
          uK (exteriorPower.oneEquiv R K x) =
        exteriorPower.pairingDual R W n d y • uK (exteriorPower.oneEquiv R K x)
      rw [exteriorPairingDual_coefficient hW n d y, algebraMap_smul A]
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  | add a b ha hb => simp only [map_add, ha, hb]

end QtSelection.Algebra
