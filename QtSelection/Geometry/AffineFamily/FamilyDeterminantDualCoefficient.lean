import QtSelection.Algebra.DualProjectiveBaseChange
import QtSelection.Geometry.AffineFamily.FamilyDeterminantCoefficientOfEq

/-!
# Coefficient extension of dual determinant lines
-/

noncomputable section

open Module QtSelection.Algebra
open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily


variable {σ R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
  {n : ℕ} (Q : AffineFamily σ R n) (Q' : AffineFamily σ T n)
  (hQ : Q.baseChange (algebraMap R T) = Q')

local notation "D" => ⋀[R]^n (MvPolynomial σ R ⧸ Q.ideal)
local notation "D'" => ⋀[T]^n (MvPolynomial σ T ⧸ Q'.ideal)

include hQ in
/-- The coefficient extension of the dual determinant of the quotient family. -/
def familyDeterminantDualCoefficientEquiv :
    T ⊗[R] Dual R D ≃ₗ[T] Dual T D' := by
  let : Module.Projective R D := exteriorPower_projective_of_finite_projective R _ n
  exact (moduleDualBaseChangeProjective R T D).trans
    (familyDeterminantCoefficientMapOfEq_isBaseChange Q Q' hQ).equiv.symm.dualMap

/-- The determinant dual equivalence extends a functional by coefficient
extension on the unit tensor. -/
theorem familyDeterminantDualCoefficientEquiv_one_tmul (ℓ : Dual R D) :
    familyDeterminantDualCoefficientEquiv Q Q' hQ ((1 : T) ⊗ₜ[R] ℓ) =
      (familyDeterminantCoefficientMapOfEq_isBaseChange Q Q' hQ).toDual ℓ := by
  let h := familyDeterminantCoefficientMapOfEq_isBaseChange Q Q' hQ
  let : Module.Projective R D := exteriorPower_projective_of_finite_projective R _ n
  apply h.algHom_ext
  intro x
  have hx : h.equiv ((1 : T) ⊗ₜ[R] x) = familyDeterminantCoefficientMapOfEq Q Q' hQ x := by
    rw [IsBaseChange.equiv_tmul, one_smul]
  change moduleDualBaseChangeProjective R T D ((1 : T) ⊗ₜ[R] ℓ)
      (h.equiv.symm (familyDeterminantCoefficientMapOfEq Q Q' hQ x)) =
    h.toDual ℓ (familyDeterminantCoefficientMapOfEq Q Q' hQ x)
  rw [h.toDual_comp_apply, ← hx, LinearEquiv.symm_apply_apply,
    moduleDualBaseChangeProjective_tmul_tmul, one_mul, one_mul]

end QtSelection.Geometry.AffineFamily
