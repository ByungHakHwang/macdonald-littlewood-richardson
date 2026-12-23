import QtSelection.Geometry.Canonical.AffineIntersectionMorphismGluing
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.CompatibleChartOverlapAffine
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualQuasicoherence

/-!
# The ordered canonical determinant from the sections of pairwise intersections
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character

universe u

set_option maxHeartbeats 1500000

variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)
  [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))]
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)


end QtSelection.Geometry.MonomialChart.Atlas
