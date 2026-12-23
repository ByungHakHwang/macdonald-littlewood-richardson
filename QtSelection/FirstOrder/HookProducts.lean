import QtSelection.FirstOrder.Diagonal
import QtSelection.FirstOrder.HookLengths

/-!
# First-order coefficients of hook products

Every hook ratio is a unit of the diagonal localization. The dual numbers of
the form `1 + εu` form a group, with multiplication corresponding to addition
of the coefficients `u`. This accounts for negative hook exponents as well.
-/

namespace QtSelection.FirstOrder

open TrivSqZeroExt

noncomputable section

private theorem fieldDenominator_isUnit (p : diagonalDenominators) :
    IsUnit (algebraMap ParameterPolynomial QTField p.1) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  have hp := IsFractionRing.injective ParameterPolynomial QTField (h.trans
    (map_zero (algebraMap ParameterPolynomial QTField)).symm)
  exact (mem_diagonalDenominators p.1).mp p.2 (hp ▸ map_zero polynomialResidue)

/-- The diagonal localization maps into the field of rational functions in q and t. -/
def toParameterField : DiagonalLocal →+* QTField :=
  IsLocalization.lift (M := diagonalDenominators) fieldDenominator_isUnit

theorem toParameterField_injective : Function.Injective toParameterField := by
  apply (IsLocalization.lift_injective_iff (S := DiagonalLocal) fieldDenominator_isUnit).mpr
  intro x y
  constructor
  · intro h
    simpa only [toParameterField, IsLocalization.lift_eq] using congrArg toParameterField h
  · intro h
    rw [IsFractionRing.injective ParameterPolynomial QTField h]

/-- The two binomial factors of a hook are invertible in the diagonal localization. -/
def localHookRatio (h : Hook) : DiagonalLocalˣ :=
  (IsLocalization.map_units DiagonalLocal
    ⟨binomial h.1 (h.2 + 1), binomial_mem_diagonalDenominators _ _ (by omega)⟩).unit /
  (IsLocalization.map_units DiagonalLocal
    ⟨binomial (h.1 + 1) h.2, binomial_mem_diagonalDenominators _ _ (by omega)⟩).unit

private theorem coe_localHookRatio (h : Hook) :
    (localHookRatio h : DiagonalLocal) =
      binomialFraction h.1 (h.2 + 1) (h.1 + 1) h.2 (by omega) := by
  apply IsLocalization.eq_mk'_iff_mul_eq.mpr
  simp only [localHookRatio, div_eq_mul_inv, Units.val_mul, IsUnit.unit_spec]
  rw [mul_assoc, IsUnit.val_inv_mul, mul_one]

theorem toParameterField_localHookRatio (h : Hook) :
    toParameterField (localHookRatio h : DiagonalLocal) = hookRatio h := by
  rw [coe_localHookRatio, binomialFraction]
  apply (IsLocalization.lift_mk'_spec fieldDenominator_isUnit _ _ _).mpr
  change hookLower h = hookUpper h * (hookLower h / hookUpper h)
  rw [mul_comm, div_mul_cancel₀ _ (hookUpper_ne_zero h)]

/-- Signed hook product represented as a unit of the diagonal localization. -/
def localHookProduct (β : Hook →₀ ℤ) : DiagonalLocalˣ :=
  β.prod fun h n => localHookRatio h ^ n

theorem toParameterField_localHookProduct (β : Hook →₀ ℤ) :
    toParameterField (localHookProduct β : DiagonalLocal) = hookProduct β := by
  let f := Units.map toParameterField.toMonoidHom
  change ((f (localHookProduct β) : QTFieldˣ) : QTField) = hookProduct β
  simp only [hookProduct, localHookProduct, Finsupp.prod, map_prod, map_zpow, Units.coe_prod]
  apply Finset.prod_congr rfl
  intro h _
  rw [Units.val_zpow_eq_zpow_val]
  change toParameterField (localHookRatio h : DiagonalLocal) ^ β h = hookRatio h ^ β h
  rw [toParameterField_localHookRatio]

private def infinitesimalUnit {K : Type*} [CommRing K] :
    Multiplicative K →* (DualNumber K)ˣ where
  toFun x := ⟨parts 1 x.toAdd, parts 1 (-x.toAdd),
    by apply TrivSqZeroExt.ext <;> simp, by apply TrivSqZeroExt.ext <;> simp⟩
  map_one' := by
    apply Units.ext
    apply TrivSqZeroExt.ext <;> simp
  map_mul' x y := by
    apply Units.ext
    apply TrivSqZeroExt.ext <;> simp [add_comm]

private theorem map_localHookRatio (h : Hook) :
    Units.map jet.toMonoidHom (localHookRatio h) =
      infinitesimalUnit (Multiplicative.ofAdd (-weight (hookDegree h))) := by
  apply Units.ext
  change jet (localHookRatio h : DiagonalLocal) = _
  rw [coe_localHookRatio, jet_hookRatio]
  rfl

theorem jet_localHookProduct (β : Hook →₀ ℤ) :
    jet (localHookProduct β : DiagonalLocal) = parts 1 (-weightSum (hookLengthExponents β)) := by
  let delta (h : Hook) : Multiplicative DiagonalField :=
    Multiplicative.ofAdd (-weight (hookDegree h))
  have hsum : ∏ h ∈ β.support, delta h ^ β h =
      Multiplicative.ofAdd (-weightSum (hookLengthExponents β)) := by
    rw [weightSum_hookLengthExponents, Finsupp.sum]
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    simp [delta, toAdd_zpow, zsmul_eq_mul, Finset.sum_neg_distrib]
  have hjet : Units.map jet.toMonoidHom (localHookProduct β) =
      infinitesimalUnit (∏ h ∈ β.support, delta h ^ β h) := by
    simp only [localHookProduct, Finsupp.prod, map_prod, map_zpow, map_localHookRatio, delta]
  rw [hsum] at hjet
  exact congrArg (fun u : (DualNumber DiagonalField)ˣ => (u : DualNumber DiagonalField)) hjet

/-- A rational function equal to a hook product has the hook product's first-order coefficient. -/
theorem differentiate_eq_hookWeight (f : DiagonalLocal) (β : Hook →₀ ℤ)
    (hf : toParameterField f = hookProduct β) :
    differentiate f = -weightSum (hookLengthExponents β) := by
  have heq := toParameterField_injective (hf.trans (toParameterField_localHookProduct β).symm)
  simp [differentiate, heq, jet_localHookProduct]

/-- The hook-length comparison for a regular structure coefficient whose
first-order expansion and signed hook product are known. -/
theorem hookLengthExponents_of_structure_derivative (f : DiagonalLocal)
    (β : Hook →₀ ℤ) (φ : ℕ →₀ ℤ)
    (hf : toParameterField f = hookProduct β) (hφ : differentiate f = -weightSum φ)
    (r : ℕ) (hr : 0 < r) : φ r = ∑ h ∈ β.support with hookDegree h = r, β h := by
  rw [← hookLengthExponents_apply]
  exact coeff_eq_of_weightSum_eq
    (neg_injective (hφ.symm.trans (differentiate_eq_hookWeight f β hf))) r hr

end

end QtSelection.FirstOrder
