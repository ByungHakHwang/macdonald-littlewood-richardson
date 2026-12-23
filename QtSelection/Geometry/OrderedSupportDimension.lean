import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Dimension bookkeeping for support strata of the ordered triple

The geometric inputs are an upper bound on the punctual factors and a lower
bound on the dimension of a component. This module computes the contribution
of the support pattern to those bounds.
-/

namespace QtSelection.Geometry.OrderedSupport

variable {ι : Type*} [Fintype ι]

/-- Count the support centres common to the two inputs. -/
def sharedCount (l r : ι → ℕ) : ℕ := ∑ i, if 0 < l i ∧ 0 < r i then 1 else 0

/-- The dimension bound from two centre coordinates and three punctual factors per centre. -/
def dimensionBudget (l r : ι → ℕ) : ℕ :=
  2 * Fintype.card ι + (∑ i, (l i - 1)) + (∑ i, (r i - 1)) + (∑ i, (l i + r i - 1))

private theorem local_budget (a b : ℕ) (h : 0 < a + b) :
    2 + (a - 1) + (b - 1) + (a + b - 1) + (if 0 < a ∧ 0 < b then 1 else 0) =
      2 * (a + b) := by
  by_cases ha : a = 0
  · subst a
    simp only [zero_add, Nat.zero_sub, add_zero, lt_self_iff_false, false_and, ite_false]
    omega
  · by_cases hb : b = 0
    · subst b
      simp only [add_zero, Nat.zero_sub, lt_self_iff_false, and_false, ite_false]
      omega
    · have hp : 0 < a ∧ 0 < b := ⟨Nat.pos_of_ne_zero ha, Nat.pos_of_ne_zero hb⟩
      rw [ite_eq_left hp]
      omega

/-- Each shared support centre decreases the dimension budget by one. -/
theorem dimensionBudget_add_sharedCount (l r : ι → ℕ) (h : ∀ i, 0 < l i + r i) :
    dimensionBudget l r + sharedCount l r = 2 * ((∑ i, l i) + (∑ i, r i)) := by
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ)
    (fun i _ ↦ local_budget (l i) (r i) (h i))
  calc
    _ = ∑ i, 2 * (l i + r i) := by
      simpa only [dimensionBudget, sharedCount, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using hs
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib]

end QtSelection.Geometry.OrderedSupport
