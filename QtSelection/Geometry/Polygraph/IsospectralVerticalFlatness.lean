import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.VerticalDiagonalRegularity
import QtSelection.Geometry.Polygraph.CommonBasisFlatness
import QtSelection.Geometry.Polygraph.MiddlePrefixCommonBasis

/-!
# Vertical flatness and regularity on the isospectral chart
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open MvPolynomial RingTheory.Sequence QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (K : Type u) [Field K] [CharZero K] [Algebra ℚ K] [IsAlgClosed K]
  (n : ℕ) (D : FerrersIndex.{u} (n + 1))

attribute [local instance] reducedOrderedChartVerticalAlgebra

/-- Every isospectral Ferrers chart is flat over the ordered vertical
coordinate ring. -/
theorem reducedOrderedChart_flat_vertical :
    Module.Flat (MvPolynomial (Fin (n + 1)) K) (reducedOrderedChartRing K D) :=
  reducedOrderedChart_flat_vertical_of_commonBases K n D
    fun d ↦ hasHomogeneousPrefixBasis K n (d * (n + 1))

/-- The vertical difference equations form a regular sequence at every
point of the common vertical-coordinate locus. -/
theorem orderedChartVerticalDifference_isRegular_atPrime
    (P : Ideal (reducedOrderedChartRing K D)) [P.IsPrime]
    (hP : ∀ i, orderedChartVerticalDifference K D i ∈ P) :
    IsRegular (Localization.AtPrime P)
      ((List.ofFn (orderedChartVerticalDifference K D)).map
        (algebraMap (reducedOrderedChartRing K D) (Localization.AtPrime P))) := by
  let : Module.Flat (MvPolynomial (Fin (n + 1)) K) (reducedOrderedChartRing K D) :=
    reducedOrderedChart_flat_vertical K n D
  exact orderedChartVerticalDifference_isRegular_atPrime_of_flat K D P hP

end QtSelection.Geometry.Polygraph
