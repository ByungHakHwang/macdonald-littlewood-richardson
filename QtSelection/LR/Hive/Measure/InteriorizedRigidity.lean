import QtSelection.LR.Hive.Measure.InteriorizedBoundaryExits
import QtSelection.LR.Hive.Measure.InteriorizedLatticeMeasure

/-!
# Rigidity of the translated lattice presentation

The continued rays of the translated measure give the boundary of
the multiplicity-one triple with additional full rows. Uniqueness at
that boundary identifies the translated measure with its rigid hive.
-/

namespace QtSelection.LR.Hive.Measure

open Cone

variable {n : ℕ}

/-- An LR-one hive has a rigid translated presentation in which every
old vertex is interior and all its incident densities are preserved. -/
theorem exists_interiorizedHive_of_coefficient_eq_one {lam mu nu : YoungDiagram}
    (hLam : lam.colLen 0 ≤ n) (hMu : mu.colLen 0 ≤ n) (hNu : nu.colLen 0 ≤ n)
    (hOne : coefficient lam mu nu = 1) {h : Hive n ℝ} (hPos : h.val ∈ positiveHiveLabels n)
    (hBoundary : boundary h = realBoundary (shapeBoundary n lam mu nu)) :
    ∃ g : Hive (n+3) ℝ, g.val ∈ positiveHiveLabels (n+3) ∧ Subsingleton (Fibre (boundary g)) ∧
      LatticeDensities.fromLabels g.val = (LatticeDensities.fromLabels h.val).interiorize n := by
  let M := nu.rowLen 0
  let A := prependFullRows M 1 lam
  let B := prependFullRows M 1 mu
  let C := prependFullRows M 2 nu
  have hA : A.colLen 0 ≤ n+3 := (height_prependFullRows_le _ _ _).trans (by omega)
  have hB : B.colLen 0 ≤ n+3 := (height_prependFullRows_le _ _ _).trans (by omega)
  have hC : C.colLen 0 ≤ n+3 := (height_prependFullRows_le _ _ _).trans (by omega)
  have hCoeff : coefficient A B C = 1 := coefficient_interiorizedBoundary_eq_one hOne
  obtain ⟨g,hg,hG,hu⟩ := exists_positiveHive_of_coefficient_eq_one hA hB hC hCoeff
  let d := (positiveLabelsEquivLatticeMeasures n) ⟨h.val,hPos⟩
  let e := (positiveLabelsEquivLatticeMeasures (n+3)) ⟨g.val,hG⟩
  have hExits : d.interiorize.val.exits = e.val.exits := by
    change ((LatticeDensities.fromLabels h.val).interiorize n).exits = (LatticeDensities.fromLabels g.val).exits
    rw [LatticeDensities.interiorize_exits]
    exact (exits_fromLabels_of_interiorizedBoundary hLam hMu hNu hOne hBoundary hg).symm
  have hUnique := (hiveFibreEquivExitFibre g hG).subsingleton_congr.mp hu
  have hD : d.interiorize.val = e.val :=
    congrArg (fun q : {x : PositiveLatticeMeasure (n+3) //
      x.val.exits = (LatticeDensities.fromLabels g.val).exits} ↦ q.val.val)
      (hUnique.elim ⟨d.interiorize,hExits⟩ ⟨e,rfl⟩)
  exact ⟨g,hG,hu,hD.symm⟩

end QtSelection.LR.Hive.Measure
