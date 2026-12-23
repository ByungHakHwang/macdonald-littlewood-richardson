import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AdaptedDeterminantLine
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartDerivation
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.Smooth

/-!
# The actual relative cotangent determinant on a local test algebra
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open NestedCommutator QtSelection.Algebra

universe u


variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i, ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n)
  {R : Type u} [CommRing R] [IsLocalRing R] [Algebra S R]

variable (f : AlgHom S (nestedChartRing S D E) R)

end QtSelection.Geometry.MonomialChart.Atlas
