import QtSelection.Hook
import QtSelection.Macdonald.StableClassicalLR

/-!
# Hook products at the origin

Every upper or lower hook binomial has constant coefficient one. In the
local ring at the origin each hook ratio is therefore a unit. The conclusion
also applies to arbitrary finite integer exponents.
-/

noncomputable section

namespace QtSelection.Macdonald

open PartitionDivision.Macdonald

attribute [local instance] RingHom.ker_isPrime

local notation "O" => Localization.AtPrime (RingHom.ker originSpecialization)

@[simp] private theorem origin_lowerPolynomial (h : Hook) :
    originSpecialization (lowerPolynomial h) = 1 := by
  simp [lowerPolynomial, qPolynomial, tPolynomial]

@[simp] private theorem origin_upperPolynomial (h : Hook) :
    originSpecialization (upperPolynomial h) = 1 := by
  simp [upperPolynomial, qPolynomial, tPolynomial]

private def originUnit (p : QTPolynomial) (hp : originSpecialization p = 1) : Oˣ :=
  (IsLocalization.map_units O (M := (RingHom.ker originSpecialization).primeCompl)
    ⟨p, by rw [Ideal.mem_primeCompl_iff, RingHom.mem_ker, hp]; exact one_ne_zero⟩).unit

@[simp] private theorem coe_originUnit (p : QTPolynomial) (hp : originSpecialization p = 1) :
    (originUnit p hp : O) = algebraMap QTPolynomial O p :=
  IsUnit.unit_spec _

private def originHookRatio (h : Hook) : Oˣ :=
  originUnit (lowerPolynomial h) (origin_lowerPolynomial h) /
    originUnit (upperPolynomial h) (origin_upperPolynomial h)

private theorem map_originHookRatio {K : Type*} [Field K] (f : O →+* K) (h : Hook) :
    f (originHookRatio h : O) = f (algebraMap QTPolynomial O (lowerPolynomial h)) /
      f (algebraMap QTPolynomial O (upperPolynomial h)) := by
  let g := Units.map f.toMonoidHom
  change (g (originHookRatio h) : K) = _
  rw [originHookRatio, map_div, Units.val_div_eq_div_val]
  simp [g]

/-- A signed hook product lifted to a unit of the local ring at the origin. -/
def originHookProduct (β : Hook →₀ ℤ) : Oˣ := β.prod fun h n ↦ originHookRatio h ^ n

private theorem map_originHookProduct {K : Type*} [Field K] (f : O →+* K) (β : Hook →₀ ℤ) :
    f (originHookProduct β : O) = β.prod fun h n ↦ (f (originHookRatio h : O)) ^ n := by
  let g := Units.map f.toMonoidHom
  change (g (originHookProduct β) : K) = _
  simp only [originHookProduct, Finsupp.prod, map_prod, map_zpow, Units.coe_prod]
  apply Finset.prod_congr rfl
  intro h _
  rw [Units.val_zpow_eq_zpow_val]
  rfl

/-- The local lift of a signed hook product has the prescribed field value. -/
theorem field_originHookProduct (β : Hook →₀ ℤ) :
    algebraMap O QTField (originHookProduct β : O) = hookProduct β := by
  rw [map_originHookProduct]
  simp only [hookProduct, Finsupp.prod, map_originHookRatio, ← IsScalarTower.algebraMap_apply,
    hookRatio, hookLower, hookUpper]

end QtSelection.Macdonald
