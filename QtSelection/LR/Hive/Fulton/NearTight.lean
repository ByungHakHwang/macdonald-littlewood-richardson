import QtSelection.LR.Hive.Fulton.Hexagon
import QtSelection.LR.Hive.Fulton.UnitStep

/-!
# Unit slack propagates across the local hexagon

If the slacks of two neighboring rhombi sum to one in an integer hive,
the opposite pair consists of one tight rhombus and one with slack one.
This supplies the two local possibilities in the minimum-cycle argument
of Bürgisser–Ikenmeyer, Theorem 3.11.
-/

namespace QtSelection.LR.Hive.Fulton.UnitHexagon

variable {n : ℕ}

theorem int_opposite_slack_sums (H : UnitHexagon n) (f : Vertex n → ℤ) (k : Fin 6) :
    intRhombusSlack (H.radial k) f + intRhombusSlack (H.radial (k + 1)) f =
      intRhombusSlack (H.radial (k + 3)) f + intRhombusSlack (H.radial (k + 4)) f := by
  have h := H.opposite_slack_sums (fun p ↦ (f p : ℝ)) k
  simp only [← cast_intRhombusSlack] at h
  exact_mod_cast h

end QtSelection.LR.Hive.Fulton.UnitHexagon
