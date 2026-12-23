import QtSelection.Geometry.MonomialChart.Atlas.Smooth
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.Reduced
import QtSelection.Geometry.SmoothOverField

/-!
# Reducedness of the union graph over a characteristic-zero field
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (K : Type u) [Field K] [Algebra ℚ K]
variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

instance inputPairToBase_smooth : Smooth (inputPairToBase K hn hm) := by
  change Smooth (pullback.fst (ferrersToBase K hn) (ferrersToBase K hm) ≫ ferrersToBase K hn)
  infer_instance

instance inputPair_isReduced : AlgebraicGeometry.IsReduced (inputPair K hn hm) :=
  isReduced_of_smooth_over_field (inputPairToBase K hn hm)

instance unionGraphAmbient_isReduced : AlgebraicGeometry.IsReduced (unionGraphAmbient K hn hm h) :=
  isReduced_of_smooth_over_field
    (pullback.snd (inputPairToBase K hn hm) (ferrersToBase K h) ≫ ferrersToBase K h)

instance disjointPairOpen_isReduced :
    AlgebraicGeometry.IsReduced (disjointPairOpen K hn hm : Scheme) := by
  let : AlgebraicGeometry.IsReduced (inputPair K hn hm) := inputPair_isReduced K hn hm
  exact isReduced_of_isOpenImmersion (disjointPairOpen K hn hm).ι

/-- The actual schematic closure of the disjoint graph is already reduced. -/
theorem isReduced_globalUnionGraphClosure :
    AlgebraicGeometry.IsReduced (globalUnionGraphClosure K hn hm h) := by
  change AlgebraicGeometry.IsReduced (globalUnionGraphMap K hn hm h).image
  infer_instance

end QtSelection.Geometry.MonomialChart.Atlas
