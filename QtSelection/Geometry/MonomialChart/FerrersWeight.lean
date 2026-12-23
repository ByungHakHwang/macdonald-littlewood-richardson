import QtSelection.Geometry.MonomialChart.FerrersCover

/-!
# Positive integral weights for a finite portion of the Ferrers order
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart

open QuadraticChart (PlaneVar)

/-- The plane order compares the horizontal exponent first. -/
theorem planeOrder_lt_iff {a b : PlaneVar →₀ ℕ} :
    planeOrder.toSyn a < planeOrder.toSyn b ↔
      a .x < b .x ∨ (a .x = b .x ∧ a .y < b .y) := by
  unfold planeOrder
  change Finsupp.Lex _ (fun a b : ℕ ↦ a < b) a b ↔ _
  constructor
  · rintro ⟨i, h, hi⟩
    cases i with
    | x => exact Or.inl hi
    | y => exact Or.inr ⟨h .x (by decide), hi⟩
  · rintro (hx | ⟨he, hy⟩)
    · refine ⟨.x, ?_, hx⟩
      intro j hj
      cases j
      · change (0 : Fin 2) < 0 at hj
        exact (lt_irrefl _ hj).elim
      · change (1 : Fin 2) < 0 at hj
        omega
    · refine ⟨.y, ?_, hy⟩
      intro j hj
      cases j
      · exact he
      · change (1 : Fin 2) < 1 at hj
        exact (lt_irrefl _ hj).elim

/-- A positive horizontal weight and unit vertical weight for plane exponents. -/
def planeWeight (d : ℕ) (a : PlaneVar →₀ ℕ) : ℕ := d * a .x + a .y

/-- If the vertical component of the smaller exponent is bounded, the
corresponding integral weight strictly preserves the lexicographic comparison. -/
theorem planeWeight_lt_of_planeOrder_lt {a b : PlaneVar →₀ ℕ} {N : ℕ}
    (ha : a .y ≤ N) (h : planeOrder.toSyn a < planeOrder.toSyn b) :
    planeWeight (N + 1) a < planeWeight (N + 1) b := by
  rcases planeOrder_lt_iff.mp h with hx | ⟨he, hy⟩
  · have hm := Nat.mul_le_mul_left (N + 1) (Nat.succ_le_of_lt hx)
    rw [Nat.succ_eq_add_one, mul_add, mul_one] at hm
    unfold planeWeight
    omega
  · unfold planeWeight
    rw [he]
    exact Nat.add_lt_add_left hy _

end QtSelection.Geometry.MonomialChart
