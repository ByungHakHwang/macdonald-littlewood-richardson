import QtSelection.LR.Hive.Bridge
import QtSelection.LR.Schur

/-!
# Littlewood–Richardson coefficients and hive counts
-/

namespace QtSelection.LR

/-- At every rank large enough for the three diagrams, the classical
Littlewood–Richardson coefficient is the number of integer hives with their boundary. -/
theorem coefficient_eq_hive_count {n : ℕ} {lam mu nu : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) (hnu : nu.colLen 0 ≤ n) :
    coefficient lam mu nu = Hive.count (Hive.shapeBoundary n lam mu nu) := by
  simpa only [coefficient] using (Hive.count_shapeBoundary_eq_lrTableau hlam hmu hnu).symm

/-- A positive Littlewood–Richardson coefficient is equivalent to a nonempty
integer hive fibre at every compatible rank. -/
theorem coefficient_pos_iff_nonempty_hive {n : ℕ} {lam mu nu : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) (hnu : nu.colLen 0 ≤ n) :
    0 < coefficient lam mu nu ↔ Nonempty (Hive.Fibre (Hive.shapeBoundary n lam mu nu)) := by
  rw [coefficient_eq_hive_count hlam hmu hnu, Hive.count_eq_natCard, Nat.card_pos_iff]
  exact ⟨And.left, fun hex => ⟨hex, Hive.finite_integerFibre _⟩⟩

end QtSelection.LR
