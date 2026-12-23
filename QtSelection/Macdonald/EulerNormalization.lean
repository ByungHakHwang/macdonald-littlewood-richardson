import QtSelection.Macdonald.EulerNormalization.HookOrigin
import QtSelection.Macdonald.EulerNormalization.OriginMonomial
import QtSelection.Macdonald.FirstOrder

/-!
# Removing the Laurent monomial in the Euler formula

For an actual stable Macdonald structure coefficient, a signed Laurent
monomial multiplying a hook product must be one. Origin regularity rules out
negative exponents. The diagonal value is then the signed monomial in one
variable. It equals the constant Littlewood–Richardson coefficient, which
forces both exponents and the sign.
-/

noncomputable section

namespace QtSelection.Macdonald

open FirstOrder PartitionDivision.Macdonald

attribute [local instance] RingHom.ker_isPrime

private theorem map_C_toQTField (s : ℚ) :
    algebraMap QTPolynomial QTField (MvPolynomial.C s) = algebraMap ℚ QTField s := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

private theorem map_polynomial_toParameterField (P : QTPolynomial) :
    toParameterField (algebraMap QTPolynomial DiagonalLocal P) = algebraMap QTPolynomial QTField P :=
  IsLocalization.lift_eq _ P

private theorem residue_polynomial (P : QTPolynomial) :
    residue (algebraMap QTPolynomial DiagonalLocal P) = polynomialResidue P := by
  change (jet (algebraMap QTPolynomial DiagonalLocal P)).fst = _
  rw [jet_algebraMap]
  rfl

private theorem residue_localHookProduct (β : Hook →₀ ℤ) :
    residue (localHookProduct β : DiagonalLocal) = 1 := by
  change (jet (localHookProduct β : DiagonalLocal)).fst = 1
  rw [jet_localHookProduct]
  rfl

/-- The signed Laurent monomial relating a stable Macdonald structure
coefficient to a finite hook product is trivial, and the LR coefficient is one. -/
theorem stableStructureCoeff_hookProduct_of_laurent_factor (lam mu nu : YoungDiagram)
    (β : Hook →₀ ℤ) (s : ℚ) (u v : ℤ) (hs : s = 1 ∨ s = -1)
    (h : stableStructureCoeff lam mu nu =
      (algebraMap ℚ QTField s * qParameter ^ u * tParameter ^ v) * hookProduct β) :
    LR.coefficient lam mu nu = 1 ∧ s = 1 ∧ u = 0 ∧ v = 0 ∧
      stableStructureCoeff lam mu nu = hookProduct β := by
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  obtain ⟨o, d, ho, hd, -, hdRes⟩ := stableStructureCoeff_regular_with_lrCoefficient lam mu nu
  let U := originHookProduct β
  let x : OriginLocalRing := o * (↑U⁻¹ : OriginLocalRing)
  have hxu : x * (↑U : OriginLocalRing) = o := by simp [x, mul_assoc]
  let m := algebraMap ℚ QTField s * qParameter ^ u * tParameter ^ v
  have hHook : algebraMap OriginLocalRing QTField (↑U : OriginLocalRing) = hookProduct β :=
    field_originHookProduct β
  have hMap : algebraMap OriginLocalRing QTField x = m := by
    apply mul_right_cancel₀ (hookProduct_ne_zero β)
    simpa only [map_mul, hHook, ho, h] using
      congrArg (algebraMap OriginLocalRing QTField) hxu
  obtain ⟨hu, hv⟩ := nonneg_of_origin_regular_signedLaurentMonomial x s u v hs0 hMap
  have hQpow : qParameter ^ u = qParameter ^ u.toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hu]
  have hTpow : tParameter ^ v = tParameter ^ v.toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hv]
  let P : QTPolynomial := MvPolynomial.C s * qPolynomial ^ u.toNat * tPolynomial ^ v.toNat
  have hP : algebraMap QTPolynomial QTField P = m := by
    simp only [P, m, map_mul, map_pow, map_C_toQTField, hQpow, hTpow]
    rfl
  have hDiag : diagonalLocalEquiv d = algebraMap QTPolynomial DiagonalLocal P *
      (localHookProduct β : DiagonalLocal) := by
    apply toParameterField_injective
    rw [toParameterField_diagonalLocalEquiv, hd, h, map_mul, map_polynomial_toParameterField,
      hP, toParameterField_localHookProduct]
  have hRes := congrArg residue hDiag
  rw [residue_diagonalLocalEquiv, hdRes, map_natCast, map_mul, residue_localHookProduct, mul_one,
    residue_polynomial] at hRes
  have hC : polynomialResidue (MvPolynomial.C s) = algebraMap ℚ (RatFunc ℚ) s := by
    rw [polynomialResidue_eq_eval, MvPolynomial.eval₂Hom_C]
  simp only [P, map_mul, map_pow, hC, qPolynomial, tPolynomial, polynomialResidue_X] at hRes
  have hPoly : Polynomial.C (LR.coefficient lam mu nu : ℚ) =
      Polynomial.C s * Polynomial.X ^ (u.toNat + v.toNat) := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_mul, map_pow, RatFunc.algebraMap_X, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, map_natCast, hRes, pow_add, mul_assoc]
  have hCoeff := congrArg (Polynomial.coeff · (u.toNat + v.toNat)) hPoly
  simp only [Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow] at hCoeff
  split_ifs at hCoeff with hTotal
  swap
  · exact (hs0 hCoeff.symm).elim
  have hU : u = 0 := by omega
  have hV : v = 0 := by omega
  have hS : s = (LR.coefficient lam mu nu : ℚ) := hCoeff.symm
  have hsNonneg : 0 ≤ s := hS.symm ▸ Nat.cast_nonneg (LR.coefficient lam mu nu)
  have hS1 : s = 1 := hs.resolve_right (ne_of_gt (lt_of_lt_of_le (by norm_num) hsNonneg))
  have hOne : LR.coefficient lam mu nu = 1 := by exact_mod_cast hS.symm.trans hS1
  exact ⟨hOne, hS1, hU, hV, by simpa [hS1, hU, hV] using h⟩

end QtSelection.Macdonald
