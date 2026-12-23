import QtSelection.Geometry.Character.ActualGraphTripleChartQuotient
import QtSelection.Geometry.Character.TripleChartTorus

/-!
# Torus stability of the actual defining ideal on a named triple chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas Replication


variable (K : Type u) [Field K] {n m : ℕ}
  (L : FerrersIndex.{u} n) (M : FerrersIndex.{u} m) (N : FerrersIndex.{u} (n + m))
  (hn : 0 < n) (hm : 0 < m)


end QtSelection.Geometry.Character
