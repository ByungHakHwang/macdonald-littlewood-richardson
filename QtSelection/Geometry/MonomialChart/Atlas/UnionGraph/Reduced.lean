import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.GlobalClosure
import QtSelection.Geometry.SchemeReduction

/-!
# The reduced closure of the disjoint-union graph
-/

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

variable (S : Type u) [CommRing S] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
variable (h : 0 < n + m)

/-- The closure with its reduced structure. -/
abbrev reducedUnionGraphClosure : Scheme.{u} := schemeReduction (globalUnionGraphClosure S hn hm h)

/-- The reduced graph is a closed subscheme of the three Hilbert schemes. -/
abbrev reducedUnionGraphClosureToAmbient : reducedUnionGraphClosure S hn hm h ⟶
    unionGraphAmbient S hn hm h := schemeReductionι _ ≫ (globalUnionGraphMap S hn hm h).imageι

instance : IsClosedImmersion (reducedUnionGraphClosureToAmbient S hn hm h) := inferInstance

end QtSelection.Geometry.MonomialChart.Atlas
