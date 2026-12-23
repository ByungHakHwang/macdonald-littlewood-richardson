import QtSelection.LR.Hive.Measure.Dual.RestoredDeflationNetwork
import QtSelection.LR.Hive.Measure.Dual.GeneralBoundaryWordSwap
import QtSelection.LR.Hive.Measure.Planar.LatticeBranchDualWord

/-!
# The three boundary words of the full deflation

The actual balanced unreflected finite network gives all three boundary
words in the same construction. The starting measure may have a
primal origin tripod or off-grid subdivisions of a lattice edge.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone BoundaryWord

variable {n : ℕ}

/-- All three swapped boundary words of one balanced unreflected network. -/
theorem restoredDeflationNetwork_words_of_integral_exits {f : Vertex n → ℝ} {origin : ℝ}
    (hf : f ∈ positiveHiveLabels n) (hc : 0 ≤ origin)
    (density : EdgeOrientation → ℕ → ℕ)
    (hDensity : ∀ d j, j ≤ n → (density d j : ℝ) = sideExitWithOrigin f origin d j) :
    let N := restoredDeflationNetwork hf hc
    N.Balanced ∧
      ∀ d,
        let weight := ∑ j ∈ Finset.range (n + 1), density d j
        (weight : ℝ) = outputPart f 1 + origin ∧
        exitWord weight (fun j ↦ N.exitDensity d (j : ℝ)) =
          (exitWord n (density d)).map Step.swap := by
  let N := restoredDeflationNetwork hf hc
  refine ⟨N.balanced, fun d ↦ ?_⟩
  have hWord := unreflectedDual_exitWord_of_integral_side f origin d (density d) (hDensity d)
  have hRays : (fun j : ℕ ↦ N.exitDensity d (j : ℝ)) =
      unreflectedDualRayMultiplicity f origin d :=
    funext fun j ↦ restoredDeflationNetwork_exitDensity_natCast hf hc d j
  exact ⟨hWord.1, hRays.symm ▸ hWord.2⟩

/-- An arbitrary nonnegative balanced lattice measure with integral exits
has the complete finite dual with the required boundary words, including
a primal origin tripod and trailing zero output rows. -/
theorem finiteDeflationNetwork_of_integral_latticeMeasure (D : LatticeDensities ℝ)
    (h : HasTriangularSupport D n) (hBal : D.Balanced n)
    (hNonneg : ∀ a : DensityIndex n, 0 ≤ D.atIndex a)
    (density : EdgeOrientation → ℕ → ℕ)
    (hDensity : ∀ d j, j ≤ n → (density d j : ℝ) = latticeSideExit D n d j) :
    ∃ f : positiveHiveLabels n,
      LatticeDensities.fromLabels f.val = D - originTripod n (D.diagonalExit 0) ∧
      let N := restoredDeflationNetwork f.property
        (show 0 ≤ D.diagonalExit 0 from hNonneg (.rayDiagonal 0 (Nat.zero_le n)))
      N.Balanced ∧
        ∀ d,
          let weight := ∑ j ∈ Finset.range (n + 1), density d j
          (weight : ℝ) = outputPart f.val 1 + D.diagonalExit 0 ∧
          exitWord weight (fun j ↦ N.exitDensity d (j : ℝ)) =
            (exitWord n (density d)).map Step.swap := by
  obtain ⟨f, hF, hExits⟩ := exists_positiveHive_sideExits_of_balanced D h hBal hNonneg
  refine ⟨f, hF, restoredDeflationNetwork_words_of_integral_exits f.property
    (hNonneg (.rayDiagonal 0 (Nat.zero_le n))) density ?_⟩
  exact fun d j hj ↦ (hDensity d j hj).trans (hExits d j hj).symm

end QtSelection.LR.Hive.Measure.Inflation

namespace QtSelection.LR.Hive.Measure.PlanarPresentation

open Saturation Cone BoundaryWord Inflation

variable {n : ℕ} {V E : Type*} [Fintype V] [Fintype E]

/-- The unreflected dual of a finite planar measure with lattice branch
points is balanced and has the swapped words of the actual primal exits. -/
theorem finiteDeflationNetwork_of_integral_latticeBranches (P : PlanarPresentation n V E)
    (hBranch : P.HasLatticeBranches) (hBal : P.Balanced)
    (density : EdgeOrientation → ℕ → ℕ)
    (hDensity : ∀ d j, j ≤ n → (density d j : ℝ) = latticeSideExit P.sample n d j) :
    ∃ f : positiveHiveLabels n,
      let D := positiveLabelsEquivLatticeMeasures n f
      let N := restoredDeflationNetwork f.property (le_refl (0 : ℝ))
      D.val = P.sample ∧
        (∀ d x, P.densityAt d x = (latticePresentation D).densityAt d x) ∧
        (∀ d x, P.exitAt d x = (latticePresentation D).exitAt d x) ∧
        N.Balanced ∧
        ∀ d,
          let weight := ∑ j ∈ Finset.range (n + 1), density d j
          (weight : ℝ) = outputPart f.val 1 ∧
          exitWord weight (fun j ↦ N.exitDensity d (j : ℝ)) =
            (exitWord n (density d)).map Step.swap := by
  obtain ⟨f, ⟨hD, hBounded, hExit⟩, _⟩ :=
    P.existsUnique_positiveHive_realization_of_latticeBranches hBranch hBal
  have hIntegral (d : EdgeOrientation) (j : ℕ) (hj : j ≤ n) :
      (density d j : ℝ) = sideExitWithOrigin f.val 0 d j := by
    have hEq : LatticeDensities.fromLabels f.val = P.sample := hD
    simpa only [sideExitWithOrigin, ite_self, add_zero, hEq] using hDensity d j hj
  have hWords := restoredDeflationNetwork_words_of_integral_exits
    f.property (le_refl (0 : ℝ)) density hIntegral
  exact ⟨f, hD, hBounded, hExit, by simpa only [add_zero] using hWords⟩

end QtSelection.LR.Hive.Measure.PlanarPresentation
