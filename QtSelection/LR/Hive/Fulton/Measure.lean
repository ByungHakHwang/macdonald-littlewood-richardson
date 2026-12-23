import QtSelection.LR.Hive.Fulton.General
import QtSelection.LR.Hive.Measure.ExitFibre

/-!
# The multiplicity-one bridge for lattice measures

For a fixed positive hive, the real fibre and the balanced nonnegative
lattice measures with its exit data are equivalent. This transports the
multiplicity-one criterion for uniqueness to the lattice measure dictionary.
-/

namespace QtSelection.LR.Hive.Fulton

open Measure

variable {n : ℕ}

/-- Lattice exit-fibre rigidity for an integral boundary is equivalent to
multiplicity one at every positive integer dilation. -/
theorem subsingleton_exitFibre_iff_count_dilations_eq_one {b : HiveBoundary n ℤ}
    (h : Fibre (realBoundary b)) (hpos : h.val.val ∈ Cone.positiveHiveLabels n) :
    Subsingleton {d : PositiveLatticeMeasure n //
      d.val.exits = (LatticeDensities.fromLabels h.val.val).exits} ↔
      ∀ d : ℕ, 0 < d → count (d • b) = 1 := by
  have equiv := hiveFibreEquivExitFibre h.val hpos
  have hTransfer : Subsingleton (Fibre (realBoundary b)) ↔ Subsingleton
      {d : PositiveLatticeMeasure n // d.val.exits = (LatticeDensities.fromLabels h.val.val).exits} := by
    simpa only [h.property] using equiv.subsingleton_congr
  rw [← hTransfer]
  constructor
  · exact fun hUnique _ hd ↦ count_dilation_eq_one_of_unique_realFibre ⟨h⟩ hUnique hd
  · intro hAll
    apply real_fibre_subsingleton_of_integral_stretches b
    intro d hd
    have hOne := hAll d hd
    rw [count_eq_natCard, Nat.card_eq_one_iff_unique] at hOne
    exact hOne.1

/-- The lattice measure of a positive real hive is rigid in its lattice
exit fibre exactly when the boundary has integer multiplicity one. -/
theorem subsingleton_exitFibre_iff_count_eq_one {b : HiveBoundary n ℤ}
    (h : Fibre (realBoundary b)) (hpos : h.val.val ∈ Cone.positiveHiveLabels n) :
    Subsingleton {d : PositiveLatticeMeasure n //
      d.val.exits = (LatticeDensities.fromLabels h.val.val).exits} ↔ count b = 1 := by
  rw [subsingleton_exitFibre_iff_count_dilations_eq_one h hpos]
  constructor
  · intro hAll
    simpa only [one_nsmul] using hAll 1 Nat.one_pos
  · exact fun hb _ hd ↦ count_dilation_eq_one_of_count_eq_one hb hd

/-- An LR-one boundary is precisely the rigidity condition for the
corresponding lattice measure's exit fibre. -/
theorem subsingleton_exitFibre_iff_coefficient_eq_one {lam mu nu : YoungDiagram}
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) (hnu : nu.colLen 0 ≤ n)
    (h : Fibre (realBoundary (shapeBoundary n lam mu nu)))
    (hpos : h.val.val ∈ Cone.positiveHiveLabels n) :
    Subsingleton {d : PositiveLatticeMeasure n //
      d.val.exits = (LatticeDensities.fromLabels h.val.val).exits} ↔ coefficient lam mu nu = 1 := by
  rw [subsingleton_exitFibre_iff_count_eq_one h hpos, coefficient_eq_hive_count hlam hmu hnu]

end QtSelection.LR.Hive.Fulton
