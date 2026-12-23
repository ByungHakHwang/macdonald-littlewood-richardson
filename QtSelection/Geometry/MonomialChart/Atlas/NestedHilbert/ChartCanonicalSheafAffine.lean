import QtSelection.Geometry.Canonical.RelativeExteriorAffine
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.CanonicalSheaf
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalWithBases

/-!
# The relative canonical sheaf on an affine chart with a free adapted complex
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open NestedCommutator QtSelection.Algebra

universe u

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n)


end QtSelection.Geometry.MonomialChart.Atlas
