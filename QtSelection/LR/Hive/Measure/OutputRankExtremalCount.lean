import QtSelection.LR.Hive.Measure.ExtremalRootRealization
import QtSelection.LR.Hive.Measure.LatticeRootReadings

/-!
# The extremal component count from root realizations

For the canonical measure of an LR-one triple, only realization of the
descendants of a root is needed to identify its extremal component count
with the spectral face dimension. Applying this on both sides of the
reflected boundary comparison gives the attachment formula.
-/

namespace QtSelection.LR.Hive.Measure

open Inflation

variable {lam mu nu : YoungDiagram}

/-- The canonical extremal component count equals the capped LR face
dimension once each root's descendants carry a balanced measure. -/
theorem finrank_cappedBoundaryDirections_eq_card_outputRankExtremalSupports_of_rootRealization
    (hOne : coefficient lam mu nu = 1)
    (hRoots : (outputRankLatticeMeasure hOne).RootDescendantsRealizable) :
    Module.finrank ℝ (cappedBoundaryDirectionSubmodule lam mu nu) =
      Fintype.card (outputRankLatticeMeasure hOne).ExtremalSupportIndex := by
  let m := outputRankLatticeMeasure hOne
  exact finrank_cappedBoundaryDirections_eq_card_extremalSupports_of_separatingEdges hOne
    (m.hasSeparatingExtremalEdges_of_rootDescendantsRealizable
      m.supportedDirection_eq_zero_of_rootEdge_readings hRoots)

end QtSelection.LR.Hive.Measure
