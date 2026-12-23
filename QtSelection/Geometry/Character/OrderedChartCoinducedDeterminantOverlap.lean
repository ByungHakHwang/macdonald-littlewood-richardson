import QtSelection.Geometry.AffineFamily.ResidualDeterminantCoinductionFamilyCongr
import QtSelection.Geometry.Character.OrderedChartRelativeDualOverlap

/-!
# Native coinduced determinant evaluations on the common ordered affine family
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical AffineFamily MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

set_option maxHeartbeats 1800000


variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  {n : ℕ} (D E : FerrersIndex.{u} n) (hn : 0 < n) (T : Type u) [CommRing T]
  [Algebra K T] [Algebra (CoordinateRing K (ferrersWords D)) T]
  [Algebra (CoordinateRing K (ferrersWords E)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) T]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) T]

variable (h : Spec.algebraMap (CoordinateRing K (ferrersWords D)) T ≫ ferrersChartInclusion K hn D =
    Spec.algebraMap (CoordinateRing K (ferrersWords E)) T ≫ ferrersChartInclusion K hn E)

variable [Flat (isospectralToHilbert K hn)]
  [Module.Projective (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Finite (CoordinateRing K (ferrersWords D)) (reducedOrderedChartRing K D)]
  [Module.Projective (CoordinateRing K (ferrersWords E)) (reducedOrderedChartRing K E)]
  [Module.Finite (CoordinateRing K (ferrersWords E)) (reducedOrderedChartRing K E)]

variable
  [Module.Finite T (orderedChartFiberRing K D T)]
  [Module.Projective T (orderedChartFiberRing K D T)]
  [Module.Finite T (orderedChartFiberRing K E T)]
  [Module.Projective T (orderedChartFiberRing K E T)]

end QtSelection.Geometry.Character
