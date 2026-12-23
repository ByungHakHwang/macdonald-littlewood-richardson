import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import QtSelection.Hook

/-!
# Hook products on the real open unit square

The lower and upper binomials both evaluate positively for parameters in
the open unit interval. Separating the signs of the exponents gives a
polynomial numerator and denominator that are positive on the whole square.
-/

noncomputable section

namespace QtSelection.Macdonald

/-- Ordinary real evaluation of the two parameter polynomial ring. -/
def evalQTPolynomialReal (q t : ℝ) : QTPolynomial →+* ℝ :=
  MvPolynomial.eval₂Hom (Rat.castHom ℝ) fun i ↦ if i = 0 then q else t

@[simp] theorem evalQTPolynomialReal_q (q t : ℝ) : evalQTPolynomialReal q t qPolynomial = q := by
  simp [evalQTPolynomialReal, qPolynomial, MvPolynomial.eval₂Hom_X']

@[simp] theorem evalQTPolynomialReal_t (q t : ℝ) : evalQTPolynomialReal q t tPolynomial = t := by
  simp [evalQTPolynomialReal, tPolynomial, MvPolynomial.eval₂Hom_X']

theorem evalQTPolynomialReal_lower_pos (h : Hook) {q t : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (ht₀ : 0 < t) (ht₁ : t < 1) :
    0 < evalQTPolynomialReal q t (lowerPolynomial h) := by
  simp only [lowerPolynomial, map_sub, map_one, map_mul, map_pow,
    evalQTPolynomialReal_q, evalQTPolynomialReal_t]
  apply sub_pos.mpr
  calc
    q ^ h.1 * t ^ (h.2 + 1) ≤ 1 * t ^ (h.2 + 1) :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hq₀.le hq₁.le) (pow_nonneg ht₀.le _)
    _ < 1 := by simpa using pow_lt_one₀ ht₀.le ht₁ (Nat.succ_ne_zero h.2)

theorem evalQTPolynomialReal_upper_pos (h : Hook) {q t : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (ht₀ : 0 < t) (ht₁ : t < 1) :
    0 < evalQTPolynomialReal q t (upperPolynomial h) := by
  simp only [upperPolynomial, map_sub, map_one, map_mul, map_pow,
    evalQTPolynomialReal_q, evalQTPolynomialReal_t]
  apply sub_pos.mpr
  calc
    q ^ (h.1 + 1) * t ^ h.2 ≤ q ^ (h.1 + 1) * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ ht₀.le ht₁.le) (pow_nonneg hq₀.le _)
    _ < 1 := by simpa using pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero h.1)

private theorem hookRatio_zpow_quotient (h : Hook) (m : ℤ) :
    hookRatio h ^ m =
      (hookLower h ^ m.toNat * hookUpper h ^ (-m).toNat) /
        (hookLower h ^ (-m).toNat * hookUpper h ^ m.toNat) := by
  nth_rewrite 1 [← Int.toNat_sub_toNat_neg m]
  rw [zpow_sub₀ (hookRatio_ne_zero h), zpow_natCast, zpow_natCast, hookRatio, div_pow, div_pow]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- A signed hook product has a single polynomial quotient presentation
whose numerator and denominator both evaluate positively at every point
of the real open unit square. -/
theorem hookProduct_exists_positive_quotient_open_unit_square (β : Hook →₀ ℤ) :
    ∃ P Q : QTPolynomial,
      hookProduct β = algebraMap QTPolynomial QTField P / algebraMap QTPolynomial QTField Q ∧
      ∀ {q t : ℝ}, 0 < q → q < 1 → 0 < t → t < 1 →
        0 < evalQTPolynomialReal q t P ∧ 0 < evalQTPolynomialReal q t Q := by
  let P := ∏ h ∈ β.support, lowerPolynomial h ^ (β h).toNat * upperPolynomial h ^ (-β h).toNat
  let Q := ∏ h ∈ β.support, lowerPolynomial h ^ (-β h).toNat * upperPolynomial h ^ (β h).toNat
  refine ⟨P, Q, ?_, ?_⟩
  · simp only [hookProduct, Finsupp.prod, P, Q, map_prod, map_pow, map_mul,
      ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun h _ ↦ hookRatio_zpow_quotient h (β h)
  · intro q t hq₀ hq₁ ht₀ ht₁
    have hpos (h : Hook) (a l : ℕ) :
        0 < evalQTPolynomialReal q t (lowerPolynomial h) ^ a *
          evalQTPolynomialReal q t (upperPolynomial h) ^ l :=
      mul_pos (pow_pos (evalQTPolynomialReal_lower_pos h hq₀ hq₁ ht₀ ht₁) _)
        (pow_pos (evalQTPolynomialReal_upper_pos h hq₀ hq₁ ht₀ ht₁) _)
    simp only [P, Q, map_prod, map_mul, map_pow]
    exact ⟨Finset.prod_pos fun h _ ↦ hpos h _ _, Finset.prod_pos fun h _ ↦ hpos h _ _⟩

end QtSelection.Macdonald
