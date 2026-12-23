import QtSelection.LR.Hive.Saturation.Flatspace.SmallOfRegular
import QtSelection.LR.Hive.Saturation.ScaleReduction
import QtSelection.LR.Hive.Saturation.SmallFlatspaceIntegrality

/-!
# Hive saturation

Buch's flatspace argument converts a nonempty real hive fibre over an
integral boundary to a nonempty integer fibre. It yields saturation for
integer hive counts and the classical Littlewood–Richardson coefficient.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

/-- A feasible real hive with integral boundary slopes admits an integer
hive with the same boundary. -/
theorem nonempty_integerFibre_of_realFibre {b : HiveBoundary n ℤ}
    (h : Nonempty (Fibre (realBoundary b))) : Nonempty (Fibre b) :=
  nonempty_integerFibre_of_regular_smallTiles smallTiles_of_regular_of_no_increasable h

/-- Integer and real feasibility agree on integral boundaries. -/
theorem nonempty_realFibre_iff_integerFibre (b : HiveBoundary n ℤ) :
    Nonempty (Fibre (realBoundary b)) ↔ Nonempty (Fibre b) := by
  refine ⟨nonempty_integerFibre_of_realFibre, fun h ↦ ?_⟩
  apply nonempty_realFibre_of_scaled_integerFibre (d := 1) Nat.one_pos
  simpa using h

/-- Integer hive feasibility is invariant under positive scaling of the
boundary. -/
theorem nonempty_integerFibre_scaled_iff (b : HiveBoundary n ℤ) {d : ℕ} (hd : 0 < d) :
    Nonempty (Fibre (d • b)) ↔ Nonempty (Fibre b) :=
  nonempty_integerFibre_scaled_iff_of_realization (fun _ ↦ nonempty_integerFibre_of_realFibre) b hd

/-- Positive scaling preserves and reflects positivity of the integer
hive count. -/
theorem count_scaled_pos_iff (b : HiveBoundary n ℤ) {d : ℕ} (hd : 0 < d) :
    0 < count (d • b) ↔ 0 < count b :=
  count_scaled_pos_iff_of_realization (fun _ ↦ nonempty_integerFibre_of_realFibre) b hd

end QtSelection.LR.Hive.Saturation

namespace QtSelection.LR

/-- The Littlewood–Richardson saturation theorem. -/
theorem coefficient_stretch_pos_iff {d : ℕ} (hd : 0 < d) (lam mu nu : YoungDiagram) :
    0 < coefficient (stretch d lam) (stretch d mu) (stretch d nu) ↔ 0 < coefficient lam mu nu :=
  coefficient_stretch_pos_iff_of_hive_realization
    (fun _ _ ↦ Hive.Saturation.nonempty_integerFibre_of_realFibre) hd lam mu nu

end QtSelection.LR
