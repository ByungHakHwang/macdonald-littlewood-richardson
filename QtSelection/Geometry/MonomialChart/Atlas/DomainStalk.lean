import QtSelection.Geometry.MonomialChart.Atlas.Smooth
import QtSelection.Geometry.SmoothStalkOverField

/-!
# Domain stalks of the plane Hilbert scheme
-/

noncomputable section

open AlgebraicGeometry

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (K : Type u) [Field K] [Algebra ℚ K]

/-- The stalk of the Ferrers atlas at any of its points is an integral domain. -/
theorem isDomain_ferrersScheme_stalk {n : ℕ} (hn : 0 < n) (x : ferrersScheme K hn) :
    IsDomain ((ferrersScheme K hn).presheaf.stalk x) :=
  isDomain_stalk_of_smooth_over_field (ferrersToBase K hn) x

end QtSelection.Geometry.MonomialChart.Atlas
