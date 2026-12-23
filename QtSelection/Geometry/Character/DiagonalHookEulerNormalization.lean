import QtSelection.Geometry.Character.MonomialPolynomialTorEulerAllLengths
import QtSelection.Hook.Statistics
import QtSelection.Macdonald.EmptyInput

/-!
# The hook character for the identity union graph

The conormal Euler factors of the diagonal are those of the cotangent
space of the surviving diagram. Its determinant weight turns this
Laurent product into the hook-normalized Macdonald coefficient.
-/

noncomputable section

open AlgebraicGeometry

namespace QtSelection.Geometry.Character

open _root_.QtSelection.Macdonald YoungDiagram

private theorem diagonalNegativeBinomial (h : Hook) :
    1 - (qParameter⁻¹) ^ h.1 * (tParameter⁻¹) ^ (h.2 + 1) =
      (-1 : QTField) * (qParameter⁻¹) ^ h.1 * (tParameter⁻¹) ^ (h.2 + 1) * hookLower h := by
  rw [hookLower_eq]
  simp only [inv_pow]
  field_simp [qParameter_ne_zero, tParameter_ne_zero]
  ring

/-- The determinant twist and the diagonal conormal Euler product give
the expected signed hook character of the surviving diagram. -/
theorem diagonalDeterminant_mul_hookEuler (D : YoungDiagram) :
    (qParameter ^ (∑ c ∈ D.cells, c.2) * (tParameter⁻¹) ^ diagramNStatistic D) *
      (∏ c ∈ D.cells, hookUpper (hook D c) *
        (1 - (qParameter⁻¹) ^ arm D c * (tParameter⁻¹) ^ (leg D c + 1))) =
    (-1 : QTField) ^ D.card * (tParameter⁻¹) ^ (D.card + diagramNStatistic D + diagramNStatistic D) *
      diagramLowerProduct D * diagramUpperProduct D := by
  have hNeg := fun c : ℕ × ℕ ↦ diagonalNegativeBinomial (hook D c)
  have hLeg : (∑ c ∈ D.cells, leg D c) = diagramNStatistic D := sum_leg_eq_row_sum D
  simp only [hook] at hNeg
  simp_rw [hNeg]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sum_arm_eq_column_sum,
    hLeg]
  let a := ∑ c ∈ D.cells, c.2
  have hCancel : qParameter ^ a * (qParameter⁻¹) ^ a = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ qParameter_ne_zero)]
  change _ = (-1 : QTField) ^ D.card * (tParameter⁻¹) ^
    (D.card + diagramNStatistic D + diagramNStatistic D) * diagramLowerProduct D * diagramUpperProduct D
  calc
    _ = (qParameter ^ a * (qParameter⁻¹) ^ a) *
      ((-1 : QTField) ^ D.card * (tParameter⁻¹) ^ (D.card + diagramNStatistic D + diagramNStatistic D) *
        diagramLowerProduct D * diagramUpperProduct D) := by
          simp only [a, diagramLowerProduct, diagramUpperProduct, hook, pow_add]
          ring_nf
          rfl
    _ = _ := by rw [hCancel, one_mul]

/-- On the matching diagonal the left-empty and right-empty polynomial Tor
characters agree with the determinant-twisted cotangent Euler product. -/
theorem emptyInputDiagonalHookEuler_eq_monomialPolynomialTor {K : Type}
    [Field K] [CharZero K] [IsAlgClosed K] (D : YoungDiagram) (ev : QTField →+* K)
    (hFlat : ∀ (n : ℕ) (hn : 0 < n), Flat (MonomialChart.Atlas.isospectralToHilbert K hn)) :
    let q := Units.map ev.toMonoidHom (Units.mk0 qParameter qParameter_ne_zero)
    let t := Units.map ev.toMonoidHom (Units.mk0 tParameter tParameter_ne_zero)
    let value := ev ((qParameter ^ (∑ c ∈ D.cells, c.2) * (tParameter⁻¹) ^ diagramNStatistic D) *
      (∏ c ∈ D.cells, hookUpper (hook D c) *
        (1 - (qParameter⁻¹) ^ arm D c * (tParameter⁻¹) ^ (leg D c + 1))))
    monomialPolynomialTorEulerTraceAllLengths K ⊥ D D (n := 0) (m := D.card)
      rfl rfl (Nat.zero_add D.card).symm q t⁻¹ = value ∧
    monomialPolynomialTorEulerTraceAllLengths K D ⊥ D (n := D.card) (m := 0)
      rfl rfl rfl q t⁻¹ = value := by
  dsimp only
  rw [diagonalDeterminant_mul_hookEuler]
  constructor
  · refine (monomialPolynomialTorEulerTraceAllLengths_eq_mapped_structureCoeff K ⊥ D D
      (n := 0) (m := D.card) rfl rfl (Nat.zero_add D.card).symm ev (hFlat _) (hFlat _) (hFlat _)).trans ?_
    simp [YoungDiagram.card, diagramNStatistic, diagramLowerProduct, stableStructureCoeff_bot_left]
  · refine (monomialPolynomialTorEulerTraceAllLengths_eq_mapped_structureCoeff K D ⊥ D
      (n := D.card) (m := 0) rfl rfl rfl ev (hFlat _) (hFlat _) (hFlat _)).trans ?_
    simp [YoungDiagram.card, diagramNStatistic, diagramLowerProduct, stableStructureCoeff_bot_right]

end QtSelection.Geometry.Character
