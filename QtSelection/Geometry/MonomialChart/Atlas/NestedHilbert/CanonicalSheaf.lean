import QtSelection.Geometry.Canonical.RelativeDeterminant
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.AffinePair

/-!
# The relative canonical sheaf of the consecutive nested Hilbert scheme
-/

noncomputable section

open AlgebraicGeometry

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

/-- The relative exterior cotangent sheaf in the dimension of the
consecutive nested Hilbert scheme. -/
def nestedHilbertCanonicalSheaf (S : Type u) [CommRing S] (n : ℕ) :
    (nestedHilbertScheme S n (n + 1)).Modules :=
  Canonical.relativeExteriorCotangentSheaf S (nestedHilbertToBase S n (n + 1)) (2 * (n + 1))

end QtSelection.Geometry.MonomialChart.Atlas
