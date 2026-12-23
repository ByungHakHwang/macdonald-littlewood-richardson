import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.NestedCanonicalResidualAffineEvaluation

/-!
# Canonical-residual evaluation on native affine differential wedges
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical NestedCommutator

universe u

set_option maxHeartbeats 1100000

variable (S T : Type u) [CommRing S] [CommRing T] [Algebra S T] {n : ℕ}
  (q : Spec (CommRingCat.of T) ⟶ nestedHilbertScheme S n (n + 1)) [IsOpenImmersion q]
  (hq : q ≫ nestedHilbertToBase S n (n + 1) = Spec.algebraMap S T)


end QtSelection.Geometry.MonomialChart.Atlas
