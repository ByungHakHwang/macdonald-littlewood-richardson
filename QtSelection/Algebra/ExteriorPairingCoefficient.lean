import QtSelection.Algebra.SplitComplexBaseChange
import QtSelection.Algebra.ExteriorDualProjective

/-!
# Coefficient extension of exterior evaluation
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Algebra

set_option quotPrecheck false
set_option hygiene false
local notation "extMap" => exteriorCoefficientMap (A := A)
set_option hygiene true

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- Transporting a module and its dual across a scalar extension carries
their exterior evaluation to the coefficient image of the same scalar. -/
theorem exteriorPairingDual_coefficient {u : M →ₗ[R] N} (hu : IsBaseChange A u) (n : ℕ)
    (x : ⋀[R]^n (Dual R M)) (y : ⋀[R]^n M) :
    exteriorPower.pairingDual A N n (extMap n hu.toDual x) (extMap n u y) =
      algebraMap R A (exteriorPower.pairingDual R M n x y) := by
  let e := ((exteriorPower.pairingDual A N n).restrictScalars₁₂ R R).compl₁₂
    (extMap n hu.toDual) (extMap n u)
  let f := ((Algebra.linearMap R A).compRight R).comp (exteriorPower.pairingDual R M n)
  have he : e = f := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro a
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro b
    change exteriorPower.pairingDual A N n (extMap n hu.toDual (exteriorPower.ιMulti R n a))
        (extMap n u (exteriorPower.ιMulti R n b)) =
      algebraMap R A (exteriorPower.pairingDual R M n (exteriorPower.ιMulti R n a)
        (exteriorPower.ιMulti R n b))
    rw [exteriorCoefficientMap_ιMulti, exteriorCoefficientMap_ιMulti,
      exteriorPower.pairingDual_ιMulti_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti]
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    exact hu.toDual_comp_apply (a j) (b i)
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) y

variable {L L' : Type*} [AddCommGroup L] [Module R L]
  [AddCommGroup L'] [Module R L'] [Module A L'] [IsScalarTower R A L']
  [Module.Finite R M] [Module.Projective R M] [Module.Finite A N] [Module.Projective A N]

omit [IsScalarTower R A L'] in
/-- The cotangent-residual evaluation transports under a scalar extension
that intertwines the tangent determinant with the residual line. -/
theorem exteriorDualResidualPairing_coefficient {u : M →ₗ[R] N} (hu : IsBaseChange A u) (n : ℕ)
    (v : L →ₗ[R] L') (c : ⋀[R]^n M ≃ₗ[R] L) (c' : ⋀[A]^n N ≃ₗ[A] L')
    (hc : ∀ z, c' (extMap n u z) = v (c z))
    (x : ⋀[R]^n (Dual R M)) (y : L) :
    ((exteriorDualEquivOfFiniteProjective A N n).trans c'.symm.dualMap)
        (extMap n hu.toDual x) (v y) =
      algebraMap R A (((exteriorDualEquivOfFiniteProjective R M n).trans c.symm.dualMap) x y) := by
  obtain ⟨z, rfl⟩ := c.surjective y
  change exteriorPower.pairingDual A N n (extMap n hu.toDual x) (c'.symm (v (c z))) =
    algebraMap R A (exteriorPower.pairingDual R M n x (c.symm (c z)))
  rw [← hc, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact exteriorPairingDual_coefficient hu n x z

end QtSelection.Algebra
