import QtSelection.Geometry.Character.ConormalFormula

/-!
# Removing the determinant twist from the actual conormal Euler identity
-/

noncomputable section

namespace QtSelection.Geometry.Character

open QtSelection.Macdonald QtSelection.Geometry.Replication

variable (K : Type*) [Field K] (l : QTField →+* K) (T : DiagramTriple)
variable (V : Submodule K (DiagramTangentFamily K T.diagram))

local notation "n" => T.left.card + T.right.card
local notation "r" => n + diagramNStatistic T.left + diagramNStatistic T.right + diagramNStatistic T.output
local notation "C" => tangentConormalEulerProduct K T V
local notation "P" => diagramLowerProduct T.left * diagramLowerProduct T.right *
  diagramUpperProduct T.output * stableStructureCoeff T.left T.right T.output

/-- Comparing the oriented Macdonald character with the determinant-twisted
conormal trace gives the unshifted hook product and LR value one. -/
theorem stableStructureCoeff_eq_eulerHookProduct_of_weighted_conormal_character
    (x y : ℕ)
    (hChar : l (((-1 : QTField) ^ n * (tParameter⁻¹) ^ r) * P) =
      (l qParameter) ^ x * (l tParameter⁻¹) ^ y * l C) :
    LR.coefficient T.left T.right T.output = 1 ∧
      stableStructureCoeff T.left T.right T.output = hookProduct (eulerHookTable K T.diagram V) := by
  let s := (-1 : ℚ) ^ n
  have hs : s = 1 ∨ s = -1 := neg_one_pow_eq_or ℚ n
  refine stableStructureCoeff_eq_eulerHookProduct_of_conormal_character K T V s (x : ℤ)
    ((r : ℤ) - y) hs ?_
  have hEq : ((-1 : QTField) ^ n * (tParameter⁻¹) ^ r) * P =
      qParameter ^ x * (tParameter⁻¹) ^ y * C :=
    l.injective (by simpa only [map_mul, map_pow] using hChar)
  have hSign : (-1 : QTField) ^ n * (-1 : QTField) ^ n = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hT (k : ℕ) : (tParameter⁻¹) ^ k * tParameter ^ ((k : ℤ) - y) = (tParameter⁻¹) ^ y := by
    rw [zpow_sub₀ tParameter_ne_zero, zpow_natCast, zpow_natCast, ← mul_div_assoc,
      ← mul_pow, inv_mul_cancel₀ tParameter_ne_zero, one_pow, one_div, inv_pow]
  have hWeight := hT r
  simp only [Int.natCast_add] at hWeight
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero r (inv_ne_zero tParameter_ne_zero)))
  rw [hEq]
  simp only [s, map_pow, map_neg, map_one, zpow_natCast]
  symm
  calc
    _ = (((-1 : QTField) ^ n * (-1 : QTField) ^ n) *
        ((tParameter⁻¹) ^ r * tParameter ^ ((r : ℤ) - y))) * qParameter ^ x * C := by ac_rfl
    _ = _ := by rw [hSign, hWeight, one_mul, mul_comm ((tParameter⁻¹) ^ y)]

end QtSelection.Geometry.Character
