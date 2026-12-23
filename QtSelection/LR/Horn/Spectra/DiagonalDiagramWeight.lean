import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import PartitionDivision.TauCeti.Combinatorics.Young.Diagram

/-!
# Diagonal characters determine row lengths

Evaluating a diagonal monomial with the value two in one entry and
one in all others extracts that entry's exponent.
-/

namespace QtSelection.LR.Horn

/-- Power monomials on nonzero diagonal tuples determine their exponent vectors. -/
theorem eq_of_diag_monomial_eq {n : ℕ} {a b : Fin n → ℕ}
    (h : ∀ x : Fin n → ℂ, (∀ i, x i ≠ 0) → (∏ i, x i ^ a i) = ∏ i, x i ^ b i) : a = b := by
  funext j
  let x : Fin n → ℂ := fun i ↦ if i = j then 2 else 1
  have hx (i : Fin n) : x i ≠ 0 := by
    by_cases h : i = j <;> simp [x,h]
  have hProd (w : Fin n → ℕ) : (∏ i, x i ^ w i) = (2 : ℂ) ^ w j := by
    rw [Finset.prod_eq_single j]
    · simp [x]
    · intro i _ hij
      simp [x,hij]
    · simp
  have hp := h x hx
  rw [hProd,hProd] at hp
  have hn : (2 : ℕ) ^ a j = 2 ^ b j := by exact_mod_cast hp
  exact (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective hn

/-- For bounded diagrams, equality of the diagonal weight characters
implies equality of the diagrams. -/
theorem diagram_eq_of_diag_monomial_eq {n : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n)
    (h : ∀ x : Fin n → ℂ, (∀ i, x i ≠ 0) →
      (∏ i, x i ^ μ.rowLen i.val) = ∏ i, x i ^ ν.rowLen i.val) : μ = ν := by
  have he := eq_of_diag_monomial_eq h
  apply YoungDiagram.rowLen_injective
  funext i
  by_cases hi : i < n
  · exact congrFun he ⟨i,hi⟩
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (hμ.trans (Nat.le_of_not_gt hi)),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hν.trans (Nat.le_of_not_gt hi))]

end QtSelection.LR.Horn
