import QtSelection.LR.Hive.Fulton.Antipodal
import QtSelection.LR.Hive.Fulton.UnitStep

/-!
# Local slack of a unit turn pattern

A unit assignment can contain a negative contribution with nonnegative
total slack only when it contains the opposite acute turn with the other
sign. A loss of two occurs exactly when both acute turns contribute
negatively. These are local statements on a single native rhombus.
-/

namespace QtSelection.LR.Hive.Fulton

open Saturation

variable {n : ℕ}

theorem intRhombusSlack_eq_perimeter (f : Vertex n → ℤ) (r : RhombusIndex n) :
    intRhombusSlack r f = rhombusPerimeter f r 1 + rhombusPerimeter f r 3 := by
  simp [intRhombusSlack, rhombusPerimeter]
  ring

/-- All five directed edge differences of a rhombus are unit-bounded. -/
structure UnitTurnPattern (f : Vertex n → ℤ) (r : RhombusIndex n) : Prop where
  perimeter : ∀ k, -1 ≤ rhombusPerimeter f r k ∧ rhombusPerimeter f r k ≤ 1
  diagonal : -1 ≤ rhombusDiagonal f r ∧ rhombusDiagonal f r ≤ 1

/-- Both acute turns occur, one positive and one negative. -/
def OpposingAcuteTurns (f : Vertex n → ℤ) (r : RhombusIndex n) : Prop :=
  (RhombusCorner.downAcute.negativeSupported f r ∧ RhombusCorner.downAcute.antipodalSupported f r) ∨
    (RhombusCorner.upAcute.negativeSupported f r ∧ RhombusCorner.upAcute.antipodalSupported f r)

private theorem negativeSupported_iff (f : Vertex n → ℤ) (r : RhombusIndex n) :
    (∃ c : RhombusCorner, c.negativeSupported f r) ↔
      RhombusCorner.downAcute.negativeSupported f r ∨ RhombusCorner.upAcute.negativeSupported f r ∨
      RhombusCorner.firstObtuse.negativeSupported f r ∨ RhombusCorner.secondObtuse.negativeSupported f r := by
  constructor
  · rintro ⟨c, h⟩
    cases c <;> tauto
  · rintro (h | h | h | h)
    · exact ⟨.downAcute, h⟩
    · exact ⟨.upAcute, h⟩
    · exact ⟨.firstObtuse, h⟩
    · exact ⟨.secondObtuse, h⟩

/-- One negative contribution lowers slack unless the two acute turns
occur with opposite contributions. -/
theorem intRhombusSlack_lt_zero_iff_negative_without_opposed {f : Vertex n → ℤ} {r : RhombusIndex n}
    (h : UnitTurnPattern f r) :
    intRhombusSlack r f < 0 ↔ (∃ c : RhombusCorner, c.negativeSupported f r) ∧ ¬ OpposingAcuteTurns f r := by
  rw [intRhombusSlack_eq_perimeter, negativeSupported_iff]
  have hConservation := rhombusPerimeter_conservation f r
  have hDiagonal := rhombusDiagonal_eq_perimeter f r
  obtain ⟨h₀l, h₀u⟩ := h.perimeter 0
  obtain ⟨h₁l, h₁u⟩ := h.perimeter 1
  obtain ⟨h₂l, h₂u⟩ := h.perimeter 2
  obtain ⟨h₃l, h₃u⟩ := h.perimeter 3
  obtain ⟨hDl, hDu⟩ := h.diagonal
  simp only [OpposingAcuteTurns, RhombusCorner.negativeSupported, RhombusCorner.antipodalSupported]
  omega

/-- Double-negative slack is exactly the pair of negative acute turns. -/
theorem intRhombusSlack_eq_neg_two_iff_both_negative_acute {f : Vertex n → ℤ} {r : RhombusIndex n}
    (h : UnitTurnPattern f r) : intRhombusSlack r f = -2 ↔
      RhombusCorner.downAcute.negativeSupported f r ∧ RhombusCorner.upAcute.negativeSupported f r := by
  rw [intRhombusSlack_eq_perimeter]
  have hConservation := rhombusPerimeter_conservation f r
  obtain ⟨h₀l, h₀u⟩ := h.perimeter 0
  obtain ⟨h₁l, h₁u⟩ := h.perimeter 1
  obtain ⟨h₂l, h₂u⟩ := h.perimeter 2
  obtain ⟨h₃l, h₃u⟩ := h.perimeter 3
  simp only [RhombusCorner.negativeSupported]
  omega

end QtSelection.LR.Hive.Fulton
