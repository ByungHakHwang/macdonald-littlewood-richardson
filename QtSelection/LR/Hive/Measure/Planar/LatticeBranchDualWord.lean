import QtSelection.LR.Hive.Measure.Planar.BranchLatticeRealization
import QtSelection.LR.Hive.Measure.Dual.GeometricBoundaryWordSwap

/-!
# The dual boundary words of planar measures with lattice branches

The lattice realization identifies the original real densities. The dual
rays of its hive then give the literal boundary words without any
restriction on the coordinates of subdivision nodes.
-/

namespace QtSelection.LR.Hive.Measure.PlanarPresentation

open Saturation BoundaryWord Inflation

variable {n : ℕ} {V E : Type*} [Fintype V] [Fintype E]

/-- A balanced planar presentation with lattice branches and integral
exit densities has its three unreflected dual words obtained by swapping
the letters. Here the primal exit coordinates start from A, B, and C. -/
theorem unreflectedDualWords_of_integral_latticeBranches (P : PlanarPresentation n V E)
    (hBranch : P.HasLatticeBranches) (hBal : P.Balanced)
    (density : EdgeOrientation → ℕ → ℕ)
    (hDensity : ∀ d j, j ≤ n → (density d j : ℝ) = latticeSideExit P.sample n d j) :
    ∃ f : Cone.positiveHiveLabels n,
      let D := positiveLabelsEquivLatticeMeasures n f
      D.val = P.sample ∧
      (∀ d x, P.densityAt d x = (latticePresentation D).densityAt d x) ∧
      (∀ d x, P.exitAt d x = (latticePresentation D).exitAt d x) ∧
      ∀ d,
        let weight := ∑ j ∈ Finset.range (n + 1), density d j
        (weight : ℝ) = outputPart f.val 1 ∧
        exitWord weight (unreflectedDualRayMultiplicity f.val 0 d) =
          (exitWord n (density d)).map Step.swap := by
  obtain ⟨f, ⟨hD, hBounded, hExit⟩, _⟩ :=
    P.existsUnique_positiveHive_realization_of_latticeBranches hBranch hBal
  refine ⟨f, hD, hBounded, hExit, fun d ↦ ?_⟩
  have hIntegral (j : ℕ) (hj : j ≤ n) :
      (density d j : ℝ) = sideExitWithOrigin f.val 0 d j := by
    have hSample := hDensity d j hj
    have hEq : LatticeDensities.fromLabels f.val = P.sample := hD
    simpa only [sideExitWithOrigin, ite_self, add_zero, hEq] using hSample
  simpa only [add_zero] using
    unreflectedDual_exitWord_of_integral_side f.val 0 d (density d) hIntegral

end QtSelection.LR.Hive.Measure.PlanarPresentation
