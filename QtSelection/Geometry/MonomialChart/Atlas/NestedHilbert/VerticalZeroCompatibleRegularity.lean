import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedCompatibleChart
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalZeroRegularity

/-!
# Ordered nested vertical regularity on the compatible affine cover
-/

noncomputable section

open AlgebraicGeometry RingTheory.Sequence

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "A" => orderedNestedCompatibleChartRing K k D E
local notation "c" => orderedNestedCompatibleChartInclusion K k D E
local notation "J" => orderedNestedChartVerticalIdeal K k c
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)
variable [Flat (orderedNestedFirstToNested K k)]
variable (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))

/-- Flatness and the vertical dimension bound give a regular sequence on the
compatible affine cover at all primes of the vertical-zero locus. -/
theorem orderedNestedCompatibleChartVerticalEquation_isRegular_atPrime_of_flat
    (hDE : D.down.val.cells ⊆ E.down.val.cells)
    (hDim : topologicalKrullDim (orderedNestedVerticalZero K k) ≤ (((k + 1) + 1 : ℕ) : WithBot ℕ∞))
    (p : Ideal A) [p.IsPrime] (hp : J ≤ p) :
    IsRegular (Localization.AtPrime p) ((List.ofFn (orderedNestedChartVerticalEquation K k c)).map
      (algebraMap A (Localization.AtPrime p))) :=
  orderedNestedChartVerticalEquation_isRegular_atPrime_of_flat K k c
    (fun q hq ↦ (orderedNestedCompatibleChartRing_component_dim K k D E hDE q hq).ge)
    hDim p hp

end QtSelection.Geometry.MonomialChart.Atlas
