import QtSelection.LR.Hive.Measure.Extremal

/-!
# Signed densities and active hive directions

Every signed balanced density array supported on the base hive admits
an active direction with the same raw densities.
-/

namespace QtSelection.LR.Hive.Measure

open Cone

variable {n : ℕ}

/-- The active direction space maps onto all signed densities with
support contained in the base's positive lattice measure. -/
theorem map_densityLinear_activeKernel (f : positiveHiveLabels n) :
    (activeKernel (hiveConstraint n) f.val).map (densityLinear n) =
      ((positiveLabelsEquivLatticeMeasures n) f).supportedDirections := by
  rw [← span_activeFace_eq_activeKernel _ f.property, Submodule.map_span]
  exact span_densityLinear_image_activeFace_eq_supportedDirections f

theorem exists_activeDirection_of_signedSupported (f : positiveHiveLabels n)
    (D : LatticeDensities ℝ) (hS : D.Supported n) (hBal : D.Balanced n)
    (hZero : ∀ i : DensityIndex n, density f.val i = 0 → D.atIndex i = 0) :
    ∃ v : activeKernel (hiveConstraint n) f.val, LatticeDensities.fromLabels v.val = D := by
  have hIndex : D.atIndex ∈ ((positiveLabelsEquivLatticeMeasures n) f).supportedDirections := by
    refine ⟨mem_latticeDensitySubmodule_iff.mpr ⟨D, hS, hBal, rfl⟩, ?_⟩
    rw [support_positiveLabelsEquivLatticeMeasures]
    intro i hi
    change density f.val i ≠ 0
    intro hz
    exact hi (hZero i hz)
  rw [← map_densityLinear_activeKernel] at hIndex
  obtain ⟨v, hv, hEq⟩ := hIndex
  refine ⟨⟨v, hv⟩, LatticeDensities.eq_of_atIndex_eq (LatticeDensities.supported_fromLabels v) hS ?_⟩
  exact (funext (LatticeDensities.fromLabels_atIndex v)).trans hEq

end QtSelection.LR.Hive.Measure
